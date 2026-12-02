/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G018.Coordinates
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

def q11EdgeS005G018082P05U : Rat := ((-3716923835937311811883 : Rat) / 9859953019837409102500)
def q11EdgeS005G018082P05LogArgument : Rat := ((110306346880482333140759096295305392380005689 : Rat) / 97218673553400843178367164899949855506250000)
def q11EdgeS005G018082P05AtanArgument : Rat := ((-3716923835937311811883 : Rat) / 9822974298975000000000)
theorem q11EdgeS005G018082P05U_exact : q11EdgeS005G018082X - pinnedEdge 5 = q11EdgeS005G018082P05U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (28 : Int) * 19719906039674818205000) * (9859953019837409102500 : Int) = (-3716923835937311811883 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 5) = N3.frac (-3716923835937311811883) (9859953019837409102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P05U = N3.frac (-3716923835937311811883) (9859953019837409102500) := by simp only [q11EdgeS005G018082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3716923835937311811883 : Int) * 9859953019837409102500 = (-3716923835937311811883 : Int) * 9859953019837409102500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 5) = q11EdgeS005G018082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P05LogArgument_exact : q11EdgeS005G018082P05U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P05LogArgument := by
  have hBridge1 : q11EdgeS005G018082P05U = N3.frac (-3716923835937311811883) (9859953019837409102500) := by simp only [q11EdgeS005G018082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3716923835937311811883 : Int) * (-3716923835937311811883 : Int) * (97218673553400843178367164899949855506250000 : Int) = (13815522802158940454708471295305392380005689 : Int) * 9859953019837409102500 * 9859953019837409102500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05U * q11EdgeS005G018082P05U) = N3.frac (13815522802158940454708471295305392380005689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05U ^ 2) = (q11EdgeS005G018082P05U * q11EdgeS005G018082P05U) := pow_two q11EdgeS005G018082P05U
  have hBridge8 : (q11EdgeS005G018082P05U ^ 2) = N3.frac (13815522802158940454708471295305392380005689) (97218673553400843178367164899949855506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((13815522802158940454708471295305392380005689 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 97218673553400843178367164899949855506250000) * (97218673553400843178367164899949855506250000 : Int) = (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P05U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P05LogArgument = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 = (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P05U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P05AtanArgument_exact : q11EdgeS005G018082P05U / q11EdgeS005G018082Y = q11EdgeS005G018082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P05U = N3.frac (-3716923835937311811883) (9859953019837409102500) := by simp only [q11EdgeS005G018082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3716923835937311811883 : Int) * 3943981207934963641 * (9822974298975000000000 : Int) = (-3716923835937311811883 : Int) * 9859953019837409102500 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05U / q11EdgeS005G018082Y) = N3.frac (-3716923835937311811883) (9822974298975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P05AtanArgument = N3.frac (-3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3716923835937311811883 : Int) * 9822974298975000000000 = (-3716923835937311811883 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P05U / q11EdgeS005G018082Y) = q11EdgeS005G018082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P05LogK : Int := 0
def q11EdgeS005G018082P05LogDown : Rat := ((1247528963105 : Rat) / 1099511627776)
def q11EdgeS005G018082P05LogUp : Rat := ((623764481553 : Rat) / 549755813888)
def q11EdgeS005G018082P05LogY : Rat := ((148017335329 : Rat) / 2347040590881)
theorem q11EdgeS005G018082P05LogK_exact : logRed q11EdgeS005G018082P05LogArgument = q11EdgeS005G018082P05LogK := by
  have hBridge1 : q11EdgeS005G018082P05LogArgument = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (97218673553400843178367164899949855506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-29390473059584515370865860620976732077000791 : Int) * 110306346880482333140759096295305392380005689 + (33347047411742765766687779148815134809654022 : Int) * 97218673553400843178367164899949855506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P05LogArgument.num = (110306346880482333140759096295305392380005689 : Int) ∧ q11EdgeS005G018082P05LogArgument.den = (97218673553400843178367164899949855506250000 : Nat) := N3.canonical hInt2 (-29390473059584515370865860620976732077000791) (33347047411742765766687779148815134809654022) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 110306346880482333140759096295305392380005689 := by decide +kernel
  have hInt6 : (110306346880482333140759096295305392380005689 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 110306346880482333140759096295305392380005689 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 97218673553400843178367164899949855506250000 := by decide +kernel
  have hInt9 : (97218673553400843178367164899949855506250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 97218673553400843178367164899949855506250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (110306346880482333140759096295305392380005689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P05LogArgument / pow2z (0 : Int)) = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (110306346880482333140759096295305392380005689 : Int) * 3 ≤ (4 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 97218673553400843178367164899949855506250000 ≤ (110306346880482333140759096295305392380005689 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110306346880482333140759096295305392380005689 : Int) - (Nat.log2 97218673553400843178367164899949855506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P05LogDown_exact : rdn (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK) = q11EdgeS005G018082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogArgument = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (110306346880482333140759096295305392380005689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK) = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97218673553400843178367164899949855506250000 : Nat) := by decide +kernel
  have hInt17 : (1247528963105 : Int) * 97218673553400843178367164899949855506250000 ≤ (110306346880482333140759096295305392380005689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (110306346880482333140759096295305392380005689 : Int) * 1099511627776 < ((1247528963105 : Int)+1) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK)) = N3.frac (1247528963105) 1099511627776 := root129_rdn_cert (1247528963105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P05LogDown = N3.frac (1247528963105) (1099511627776) := by simp only [q11EdgeS005G018082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1247528963105 : Int) * 1099511627776 = (1247528963105 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK)) = q11EdgeS005G018082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P05LogUp_exact : rup (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK) = q11EdgeS005G018082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogArgument = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97218673553400843178367164899949855506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (110306346880482333140759096295305392380005689 : Int) * 1 * (97218673553400843178367164899949855506250000 : Int) = (110306346880482333140759096295305392380005689 : Int) * 97218673553400843178367164899949855506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK) = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97218673553400843178367164899949855506250000 : Nat) := by decide +kernel
  have hInt17 : ((1247528963106 : Int)-1) * 97218673553400843178367164899949855506250000 < (110306346880482333140759096295305392380005689 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (110306346880482333140759096295305392380005689 : Int) * 1099511627776 ≤ (1247528963106 : Int) * 97218673553400843178367164899949855506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK)) = N3.frac (1247528963106) 1099511627776 := root129_rup_cert (1247528963106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P05LogUp = N3.frac (623764481553) (549755813888) := by simp only [q11EdgeS005G018082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1247528963106 : Int) * 549755813888 = (623764481553 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P05LogArgument / pow2z q11EdgeS005G018082P05LogK)) = q11EdgeS005G018082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P05LogY_exact : logCoordinate q11EdgeS005G018082P05LogDown = q11EdgeS005G018082P05LogY := by
  have hBridge1 : q11EdgeS005G018082P05LogDown = N3.frac (1247528963105) (1099511627776) := by simp only [q11EdgeS005G018082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1247528963105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (148017335329 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P05LogDown - (1 : Rat)) = N3.frac (148017335329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1247528963105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2347040590881 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P05LogDown + (1 : Rat)) = N3.frac (2347040590881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (148017335329 : Int) * 1099511627776 * (2347040590881 : Int) = (148017335329 : Int) * 1099511627776 * (2347040590881 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P05LogDown - (1 : Rat)) / (q11EdgeS005G018082P05LogDown + (1 : Rat))) = N3.frac (148017335329) (2347040590881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P05LogDown = ((q11EdgeS005G018082P05LogDown - (1 : Rat)) / (q11EdgeS005G018082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P05LogDown = N3.frac (148017335329) (2347040590881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (148017335329 : Int) * 2347040590881 = (148017335329 : Int) * 2347040590881 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P05LogDown = q11EdgeS005G018082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P05LogH0 : Rat := ((93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892 : Rat) / 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685)
def q11EdgeS005G018082P05LogH1 : Rat := ((5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727 : Rat) / 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085)
def q11EdgeS005G018082P05LogH2 : Rat := ((614654251501842852491311224407843943644184283539776597267100367682079011552 : Rat) / 3064538192235001593281075322325568995555785732893608144538047679769323023485)
def q11EdgeS005G018082P05LogH3 : Rat := ((15944155981051914305231442098047295706483966219931 : Rat) / 111263785745492475337827549721510206179439132412377)
def q11EdgeS005G018082P05LogH4 : Rat := ((2251547298951646241028220 : Rat) / 20198198295891123274639257)
def q11EdgeS005G018082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P05LogP1 : Rat := ((21909131557897631538241 : Rat) / 5508599535243033620356161)
def q11EdgeS005G018082P05LogP2 : Rat := ((480010045621265899171874433120918903845374081 : Rat) / 30344668839679766001225695378593692594392490657921)
def q11EdgeS005G018082P05LogP3 : Rat := ((10516603238628758537456643805106338008522164240521112823340101731521 : Rat) / 167156628667363723269876835763212854303042858157833171520257146169235801281)
def q11EdgeS005G018082P05LogP4 : Rat := ((230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561 : Rat) / 920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241)
def q11EdgeS005G018082P05LogP5 : Rat := ((5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201 : Rat) / 5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801)
def q11EdgeS005G018082P05LogP6 : Rat := ((110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441 : Rat) / 27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961)
theorem q11EdgeS005G018082P05LogH6_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 6 0 = q11EdgeS005G018082P05LogH6 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P05LogH5_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 5 1 = q11EdgeS005G018082P05LogH5 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5508599535243033620356161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH6)) = q11EdgeS005G018082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 5 0 q11EdgeS005G018082P05LogH6 q11EdgeS005G018082P05LogH5 q11EdgeS005G018082P05LogH6_exact hBridge32
theorem q11EdgeS005G018082P05LogH4_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 4 2 = q11EdgeS005G018082P05LogH4 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH4 = N3.frac (2251547298951646241028220) (20198198295891123274639257) := by simp only [q11EdgeS005G018082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (60594594887673369823917771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (1 : Int) * (60594594887673369823917771 : Int) = (21909131557897631538241 : Int) * 5508599535243033620356161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH5) = N3.frac (21909131557897631538241) (60594594887673369823917771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60594594887673369823917771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20198198295891123274639257 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 60594594887673369823917771 + (21909131557897631538241 : Int) * 9) * (20198198295891123274639257 : Int) = (2251547298951646241028220 : Int) * 9 * 60594594887673369823917771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH5)) = N3.frac (2251547298951646241028220) (20198198295891123274639257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20198198295891123274639257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20198198295891123274639257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2251547298951646241028220 : Int) * 20198198295891123274639257 = (2251547298951646241028220 : Int) * 20198198295891123274639257 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH5)) = q11EdgeS005G018082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 4 1 q11EdgeS005G018082P05LogH5 q11EdgeS005G018082P05LogH4 q11EdgeS005G018082P05LogH5_exact hBridge32
theorem q11EdgeS005G018082P05LogH3_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 3 3 = q11EdgeS005G018082P05LogH3 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH3 = N3.frac (15944155981051914305231442098047295706483966219931) (111263785745492475337827549721510206179439132412377) := by simp only [q11EdgeS005G018082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH4 = N3.frac (2251547298951646241028220) (20198198295891123274639257) := by simp only [q11EdgeS005G018082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20198198295891123274639257 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (2251547298951646241028220 : Int) * (111263785745492475337827549721510206179439132412377 : Int) = (49329445981560685541792137831551966564090161020 : Int) * 5508599535243033620356161 * 20198198295891123274639257 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH4) = N3.frac (49329445981560685541792137831551966564090161020) (111263785745492475337827549721510206179439132412377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 111263785745492475337827549721510206179439132412377 + (49329445981560685541792137831551966564090161020 : Int) * 7) * (111263785745492475337827549721510206179439132412377 : Int) = (15944155981051914305231442098047295706483966219931 : Int) * 7 * 111263785745492475337827549721510206179439132412377 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH4)) = N3.frac (15944155981051914305231442098047295706483966219931) (111263785745492475337827549721510206179439132412377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15944155981051914305231442098047295706483966219931 : Int) * 111263785745492475337827549721510206179439132412377 = (15944155981051914305231442098047295706483966219931 : Int) * 111263785745492475337827549721510206179439132412377 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH4)) = q11EdgeS005G018082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 3 2 q11EdgeS005G018082P05LogH4 q11EdgeS005G018082P05LogH3 q11EdgeS005G018082P05LogH4_exact hBridge32
theorem q11EdgeS005G018082P05LogH2_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 2 4 = q11EdgeS005G018082P05LogH2 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH2 = N3.frac (614654251501842852491311224407843943644184283539776597267100367682079011552) (3064538192235001593281075322325568995555785732893608144538047679769323023485) := by simp only [q11EdgeS005G018082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH3 = N3.frac (15944155981051914305231442098047295706483966219931) (111263785745492475337827549721510206179439132412377) := by simp only [q11EdgeS005G018082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (111263785745492475337827549721510206179439132412377 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (612907638447000318656215064465113799111157146578721628907609535953864604697 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (15944155981051914305231442098047295706483966219931 : Int) * (612907638447000318656215064465113799111157146578721628907609535953864604697 : Int) = (349322610968506767019231988546028906605427392210993671898166345642881371 : Int) * 5508599535243033620356161 * 111263785745492475337827549721510206179439132412377 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH3) = N3.frac (349322610968506767019231988546028906605427392210993671898166345642881371) (612907638447000318656215064465113799111157146578721628907609535953864604697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (612907638447000318656215064465113799111157146578721628907609535953864604697 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3064538192235001593281075322325568995555785732893608144538047679769323023485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 612907638447000318656215064465113799111157146578721628907609535953864604697 + (349322610968506767019231988546028906605427392210993671898166345642881371 : Int) * 5) * (3064538192235001593281075322325568995555785732893608144538047679769323023485 : Int) = (614654251501842852491311224407843943644184283539776597267100367682079011552 : Int) * 5 * 612907638447000318656215064465113799111157146578721628907609535953864604697 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH3)) = N3.frac (614654251501842852491311224407843943644184283539776597267100367682079011552) (3064538192235001593281075322325568995555785732893608144538047679769323023485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3064538192235001593281075322325568995555785732893608144538047679769323023485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3064538192235001593281075322325568995555785732893608144538047679769323023485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (614654251501842852491311224407843943644184283539776597267100367682079011552 : Int) * 3064538192235001593281075322325568995555785732893608144538047679769323023485 = (614654251501842852491311224407843943644184283539776597267100367682079011552 : Int) * 3064538192235001593281075322325568995555785732893608144538047679769323023485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH3)) = q11EdgeS005G018082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 2 3 q11EdgeS005G018082P05LogH3 q11EdgeS005G018082P05LogH2 q11EdgeS005G018082P05LogH3_exact hBridge32
theorem q11EdgeS005G018082P05LogH1_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 1 5 = q11EdgeS005G018082P05LogH1 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH1 = N3.frac (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727) (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085) := by simp only [q11EdgeS005G018082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH2 = N3.frac (614654251501842852491311224407843943644184283539776597267100367682079011552) (3064538192235001593281075322325568995555785732893608144538047679769323023485) := by simp only [q11EdgeS005G018082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3064538192235001593281075322325568995555785732893608144538047679769323023485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (614654251501842852491311224407843943644184283539776597267100367682079011552 : Int) * (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) = (13466540858774972924434252499110229337478409569504359965522194786984100275145492013252322568760032 : Int) * 5508599535243033620356161 * 3064538192235001593281075322325568995555785732893608144538047679769323023485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH2) = N3.frac (13466540858774972924434252499110229337478409569504359965522194786984100275145492013252322568760032) (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 + (13466540858774972924434252499110229337478409569504359965522194786984100275145492013252322568760032 : Int) * 3) * (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) = (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727 : Int) * 3 * 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH2)) = N3.frac (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727) (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727 : Int) * 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 = (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727 : Int) * 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH2)) = q11EdgeS005G018082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 1 4 q11EdgeS005G018082P05LogH2 q11EdgeS005G018082P05LogH1 q11EdgeS005G018082P05LogH2_exact hBridge32
theorem q11EdgeS005G018082P05LogH0_exact : hsum (q11EdgeS005G018082P05LogY ^ 2) 0 6 = q11EdgeS005G018082P05LogH0 := by
  have hBridge1 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge8 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P05LogH0 = N3.frac (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892) (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685) := by simp only [q11EdgeS005G018082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P05LogH1 = N3.frac (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727) (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085) := by simp only [q11EdgeS005G018082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21909131557897631538241 : Int) * (5640571094685527039274763572455137663694494834303453535668899895862586446991152164845327796924573727 : Int) * (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) = (123580014175139869955631791875414917001022807659436784309605957222918151235801737778575143983456474585184083722620224394207 : Int) * 5508599535243033620356161 * 16881313661480256199050987959868082303071049274201847527110133103226807040148020018496226423067441085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH1) = N3.frac (123580014175139869955631791875414917001022807659436784309605957222918151235801737778575143983456474585184083722620224394207) (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 + (123580014175139869955631791875414917001022807659436784309605957222918151235801737778575143983456474585184083722620224394207 : Int) * 1) * (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) = (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892 : Int) * 1 * 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH1)) = N3.frac (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892) (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892 : Int) * 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 = (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892 : Int) * 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P05LogY ^ 2) * q11EdgeS005G018082P05LogH1)) = q11EdgeS005G018082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 0 5 q11EdgeS005G018082P05LogH1 q11EdgeS005G018082P05LogH0 q11EdgeS005G018082P05LogH1_exact hBridge32
theorem q11EdgeS005G018082P05LogP0_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P05LogP0 := by
  have hBridge1 : q11EdgeS005G018082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P05LogP1_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P05LogP1 := by
  have hBridge1 : q11EdgeS005G018082P05LogP1 = N3.frac (21909131557897631538241) (5508599535243033620356161) := by simp only [q11EdgeS005G018082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21909131557897631538241 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 1 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP0 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21909131557897631538241 : Int) * 5508599535243033620356161 = (21909131557897631538241 : Int) * 5508599535243033620356161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP0 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 0 q11EdgeS005G018082P05LogP0 q11EdgeS005G018082P05LogP1 q11EdgeS005G018082P05LogP0_exact hBridge19
theorem q11EdgeS005G018082P05LogP2_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P05LogP2 := by
  have hBridge1 : q11EdgeS005G018082P05LogP2 = N3.frac (480010045621265899171874433120918903845374081) (30344668839679766001225695378593692594392490657921) := by simp only [q11EdgeS005G018082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP1 = N3.frac (21909131557897631538241) (5508599535243033620356161) := by simp only [q11EdgeS005G018082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (30344668839679766001225695378593692594392490657921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21909131557897631538241 : Int) * (21909131557897631538241 : Int) * (30344668839679766001225695378593692594392490657921 : Int) = (480010045621265899171874433120918903845374081 : Int) * 5508599535243033620356161 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP1 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (480010045621265899171874433120918903845374081) (30344668839679766001225695378593692594392490657921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30344668839679766001225695378593692594392490657921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (30344668839679766001225695378593692594392490657921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (480010045621265899171874433120918903845374081 : Int) * 30344668839679766001225695378593692594392490657921 = (480010045621265899171874433120918903845374081 : Int) * 30344668839679766001225695378593692594392490657921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP1 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 1 q11EdgeS005G018082P05LogP1 q11EdgeS005G018082P05LogP2 q11EdgeS005G018082P05LogP1_exact hBridge19
theorem q11EdgeS005G018082P05LogP3_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P05LogP3 := by
  have hBridge1 : q11EdgeS005G018082P05LogP3 = N3.frac (10516603238628758537456643805106338008522164240521112823340101731521) (167156628667363723269876835763212854303042858157833171520257146169235801281) := by simp only [q11EdgeS005G018082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP2 = N3.frac (480010045621265899171874433120918903845374081) (30344668839679766001225695378593692594392490657921) := by simp only [q11EdgeS005G018082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (30344668839679766001225695378593692594392490657921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (167156628667363723269876835763212854303042858157833171520257146169235801281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (480010045621265899171874433120918903845374081 : Int) * (21909131557897631538241 : Int) * (167156628667363723269876835763212854303042858157833171520257146169235801281 : Int) = (10516603238628758537456643805106338008522164240521112823340101731521 : Int) * 30344668839679766001225695378593692594392490657921 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP2 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (10516603238628758537456643805106338008522164240521112823340101731521) (167156628667363723269876835763212854303042858157833171520257146169235801281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167156628667363723269876835763212854303042858157833171520257146169235801281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (167156628667363723269876835763212854303042858157833171520257146169235801281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10516603238628758537456643805106338008522164240521112823340101731521 : Int) * 167156628667363723269876835763212854303042858157833171520257146169235801281 = (10516603238628758537456643805106338008522164240521112823340101731521 : Int) * 167156628667363723269876835763212854303042858157833171520257146169235801281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP2 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 2 q11EdgeS005G018082P05LogP2 q11EdgeS005G018082P05LogP3 q11EdgeS005G018082P05LogP2_exact hBridge19
theorem q11EdgeS005G018082P05LogP4_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P05LogP4 := by
  have hBridge1 : q11EdgeS005G018082P05LogP4 = N3.frac (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561) (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241) := by simp only [q11EdgeS005G018082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP3 = N3.frac (10516603238628758537456643805106338008522164240521112823340101731521) (167156628667363723269876835763212854303042858157833171520257146169235801281) := by simp only [q11EdgeS005G018082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (167156628667363723269876835763212854303042858157833171520257146169235801281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10516603238628758537456643805106338008522164240521112823340101731521 : Int) * (21909131557897631538241 : Int) * (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 : Int) = (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561 : Int) * 167156628667363723269876835763212854303042858157833171520257146169235801281 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP3 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561) (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561 : Int) * 920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 = (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561 : Int) * 920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP3 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 3 q11EdgeS005G018082P05LogP3 q11EdgeS005G018082P05LogP4 q11EdgeS005G018082P05LogP3_exact hBridge19
theorem q11EdgeS005G018082P05LogP5_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P05LogP5 := by
  have hBridge1 : q11EdgeS005G018082P05LogP5 = N3.frac (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201) (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801) := by simp only [q11EdgeS005G018082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP4 = N3.frac (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561) (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241) := by simp only [q11EdgeS005G018082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (230409643897329769822885136227281196397844309093106285936959398996708968712963622826594561 : Int) * (21909131557897631538241 : Int) * (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 : Int) = (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201 : Int) * 920798926989832156311872070538259034712966324047373501478734532903280384008073819190703259440042241 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP4 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201) (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201 : Int) * 5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 = (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201 : Int) * 5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP4 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 4 q11EdgeS005G018082P05LogP4 q11EdgeS005G018082P05LogP5 q11EdgeS005G018082P05LogP4_exact hBridge19
theorem q11EdgeS005G018082P05LogP6_exact : (q11EdgeS005G018082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P05LogP6 := by
  have hBridge1 : q11EdgeS005G018082P05LogP6 = N3.frac (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441) (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961) := by simp only [q11EdgeS005G018082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P05LogP5 = N3.frac (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201) (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801) := by simp only [q11EdgeS005G018082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge10 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge9.trans hBridge8
  have hInt11 : (5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5048075200354943091139240198461929231269074734836488795764175340321049856849895727545606714005373693194074107201 : Int) * (21909131557897631538241 : Int) * (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 : Int) = (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441 : Int) * 5072312541268473462834033081523046647233396261336995730950809892834941323532157788213419585628242712157250637368567304596801 * 5508599535243033620356161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P05LogP5 * (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441) (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441 : Int) * 27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 = (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441 : Int) * 27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P05LogP5 * (q11EdgeS005G018082P05LogY ^ 2)) = q11EdgeS005G018082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05LogY ^ 2) 5 q11EdgeS005G018082P05LogP5 q11EdgeS005G018082P05LogP6 q11EdgeS005G018082P05LogP5_exact hBridge19
def q11EdgeS005G018082P05LogPositive : QI := ⟨((138866843947 : Rat) / 1099511627776), ((138866843949 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P05LogPositive_exact : logPos q11EdgeS005G018082P05LogArgument q11EdgeS005G018082P05LogK = q11EdgeS005G018082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P05LogArgument q11EdgeS005G018082P05LogK q11EdgeS005G018082P05LogDown q11EdgeS005G018082P05LogUp q11EdgeS005G018082P05LogY q11EdgeS005G018082P05LogH0 q11EdgeS005G018082P05LogP6 q11EdgeS005G018082P05LogPositive
    q11EdgeS005G018082P05LogDown_exact q11EdgeS005G018082P05LogUp_exact q11EdgeS005G018082P05LogY_exact q11EdgeS005G018082P05LogH0_exact q11EdgeS005G018082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05LogDown = N3.frac (1247528963105) (1099511627776) := by simp only [q11EdgeS005G018082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P05LogUp = N3.frac (623764481553) (549755813888) := by simp only [q11EdgeS005G018082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P05LogY = N3.frac (148017335329) (2347040590881) := by simp only [q11EdgeS005G018082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P05LogH0 = N3.frac (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892) (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685) := by simp only [q11EdgeS005G018082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P05LogP6 = N3.frac (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441) (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961) := by simp only [q11EdgeS005G018082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1247528963105 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2347040590881 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2347040590881 ≤ (148017335329 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (148017335329 : Int) * (93115976604097153355246238286464603449613287598837691851741120659196842415992027855024600880501239530801445768813020808668892 : Int) * (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) = (13782778733495967023477819913813469570690420145891275865463536409110588551705862499207884946073540629230788222480405111338198137294885468 : Int) * 2347040590881 * 92992396589922013485290606494589188532612264791178255067431514701973924264756226117246025736517783056216261685090400584274685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0) = N3.frac (13782778733495967023477819913813469570690420145891275865463536409110588551705862499207884946073540629230788222480405111338198137294885468) (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13782778733495967023477819913813469570690420145891275865463536409110588551705862499207884946073540629230788222480405111338198137294885468 : Int) * (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) = (27565557466991934046955639827626939141380840291782551730927072818221177103411724998415769892147081258461576444960810222676396274589770936 : Int) * 1 * 218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) = N3.frac (27565557466991934046955639827626939141380840291782551730927072818221177103411724998415769892147081258461576444960810222676396274589770936) (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (65579455640505490113666072839413555259188974959987804266759816702995569581438571030699869103257726789170337060594073100415747035662136359940432811679326420276641 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (148017335329 : Int) * (110598943678736892786268706349212528220359400089338066101157888506066286325893606750325150967083423439310186094035861975349582364973441 : Int) * (65579455640505490113666072839413555259188974959987804266759816702995569581438571030699869103257726789170337060594073100415747035662136359940432811679326420276641 : Int) = (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 2347040590881 * 27941338507438923708009830819609683148731928878126038257025106241795524713280188204286668640562868031538581241498078661969770081593164487222121240961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) = N3.frac (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089) (65579455640505490113666072839413555259188974959987804266759816702995569581438571030699869103257726789170337060594073100415747035662136359940432811679326420276641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2347040590881 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (148017335329 : Int) * (148017335329 : Int) * (5508599535243033620356161 : Int) = (21909131557897631538241 : Int) * 2347040590881 * 2347040590881 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) = N3.frac (21909131557897631538241) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P05LogY ^ 2) = (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogY) := pow_two q11EdgeS005G018082P05LogY
  have hBridge38 : (q11EdgeS005G018082P05LogY ^ 2) = N3.frac (21909131557897631538241) (5508599535243033620356161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5508599535243033620356161 - (21909131557897631538241 : Int) * 1) * (5508599535243033620356161 : Int) = (5486690403685135988817920 : Int) * 1 * 5508599535243033620356161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2)) = N3.frac (5486690403685135988817920) (5508599535243033620356161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (65579455640505490113666072839413555259188974959987804266759816702995569581438571030699869103257726789170337060594073100415747035662136359940432811679326420276641 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5508599535243033620356161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (65318629107022555226149810118842671338240227540654336679360735388963868908628497719203397262104945381116986826627591550377831139310359459481307806617975673323520 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5486690403685135988817920 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 5508599535243033620356161 * (65318629107022555226149810118842671338240227540654336679360735388963868908628497719203397262104945381116986826627591550377831139310359459481307806617975673323520 : Int) = (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 65579455640505490113666072839413555259188974959987804266759816702995569581438571030699869103257726789170337060594073100415747035662136359940432811679326420276641 * (5486690403685135988817920 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))) = N3.frac (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089) (65318629107022555226149810118842671338240227540654336679360735388963868908628497719203397262104945381116986826627591550377831139310359459481307806617975673323520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65318629107022555226149810118842671338240227540654336679360735388963868908628497719203397262104945381116986826627591550377831139310359459481307806617975673323520 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * (32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 : Int) = (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 1 * 65318629107022555226149810118842671338240227540654336679360735388963868908628497719203397262104945381116986826627591550377831139310359459481307806617975673323520 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2)))) = N3.frac (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089) (32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((623764481553 : Int) * 1099511627776 - (1247528963105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1247528963105 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1247528963105 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1247528963105 : Int) = (1 : Int) * 1099511627776 * (1247528963105 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) / q11EdgeS005G018082P05LogDown) = N3.frac (1) (1247528963105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((27565557466991934046955639827626939141380840291782551730927072818221177103411724998415769892147081258461576444960810222676396274589770936 : Int) * 32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 - (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485) * (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) = (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957 : Int) * 218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 * 32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) = N3.frac (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957) (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957 : Int) * 1 + (0 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) * (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) = (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogK : Rat) * L2.lo)) = N3.frac (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957) (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((27565557466991934046955639827626939141380840291782551730927072818221177103411724998415769892147081258461576444960810222676396274589770936 : Int) * 32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 + (16370560933528783506708656234390422164680812927920825087739454818176008353801521365940135850477335728333674295526298908956879464916378680675997089 : Int) * 218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485) * (71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872 : Int) = (9074620777582583372412364400943262836990032029060212664090089774459247677660933912212264188852773519647072919798680218109821439065972962318118051263648099911983 : Int) * 218256929439850851980225715269059465182936599293954643849662994765121717823407796429644756629085630763625984865495494535217044319210147485 * 32659314553511277613074905059421335669120113770327168339680367694481934454314248859601698631052472690558493413313795775188915569655179729740653903308987836661760 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) = N3.frac (9074620777582583372412364400943262836990032029060212664090089774459247677660933912212264188852773519647072919798680218109821439065972962318118051263648099911983) (71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1247528963105 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((9074620777582583372412364400943262836990032029060212664090089774459247677660933912212264188852773519647072919798680218109821439065972962318118051263648099911983 : Int) * 1247528963105 + (1 : Int) * 71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872) * (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) = (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947 : Int) * 71850492017724810748764791130726938472064250294719770347296808927860255799491347491123736988315439919228685509290350705415614253241395405429438587279773240655872 * 1247528963105 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) / q11EdgeS005G018082P05LogDown)) = N3.frac (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947) (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947 : Int) * 1 + (0 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) * (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Int) = (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) / q11EdgeS005G018082P05LogDown)) + ((q11EdgeS005G018082P05LogK : Rat) * L2.hi)) = N3.frac (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947) (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Nat) := by decide +kernel
  have hInt113 : (138866843947 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 ≤ (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (45373103887912556709721284371479166594513003556013440342566034614144308120298669688877537310793816915246654097607377749714605616753867760242362095987265627623957 : Int) * 1099511627776 < ((138866843947 : Int)+1) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogK : Rat) * L2.lo))) = N3.frac (138866843947) 1099511627776 := root129_rdn_cert (138866843947 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 : Nat) := by decide +kernel
  have hInt117 : ((138866843949 : Int)-1) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 < (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (45373103888200888100175984388088440275941413109747260061941851179626787155988545497167062293825237135142567769250288420762921705265717537538839395927659758611947 : Int) * 1099511627776 ≤ (138866843949 : Int) * 359252460088624053743823955653634692360321251473598851736484044639301278997456737455618684941577199596143427546451753527078071266206977027147192936398866203279360 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) / q11EdgeS005G018082P05LogDown)) + ((q11EdgeS005G018082P05LogK : Rat) * L2.hi))) = N3.frac (138866843949) 1099511627776 := root129_rup_cert (138866843949 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P05LogPositive.lo = N3.frac (138866843947) (1099511627776) := by simp only [q11EdgeS005G018082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P05LogPositive.hi = N3.frac (138866843949) (1099511627776) := by simp only [q11EdgeS005G018082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (138866843947 : Int) * 1099511627776 = (138866843947 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogK : Rat) * L2.lo))) = q11EdgeS005G018082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (138866843949 : Int) * 1099511627776 = (138866843949 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P05LogY * q11EdgeS005G018082P05LogP6) / ((1 : Rat) - (q11EdgeS005G018082P05LogY ^ 2))))) + ((q11EdgeS005G018082P05LogUp - q11EdgeS005G018082P05LogDown) / q11EdgeS005G018082P05LogDown)) + ((q11EdgeS005G018082P05LogK : Rat) * L2.hi))) = q11EdgeS005G018082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P05LogValue : QI := ⟨((138866843947 : Rat) / 1099511627776), ((138866843949 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P05LogValue_exact : logI q11EdgeS005G018082P05LogArgument = q11EdgeS005G018082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P05LogArgument q11EdgeS005G018082P05LogK q11EdgeS005G018082P05LogPositive q11EdgeS005G018082P05LogValue q11EdgeS005G018082P05LogK_exact q11EdgeS005G018082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05LogArgument = N3.frac (110306346880482333140759096295305392380005689) (97218673553400843178367164899949855506250000) := by simp only [q11EdgeS005G018082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (97218673553400843178367164899949855506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 97218673553400843178367164899949855506250000 < (110306346880482333140759096295305392380005689 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P05LogPositive.lo = N3.frac (138866843947) (1099511627776) := by simp only [q11EdgeS005G018082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P05LogPositive.hi = N3.frac (138866843949) (1099511627776) := by simp only [q11EdgeS005G018082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P05LogValue.lo = N3.frac (138866843947) (1099511627776) := by simp only [q11EdgeS005G018082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P05LogValue.hi = N3.frac (138866843949) (1099511627776) := by simp only [q11EdgeS005G018082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (138866843947 : Int) * 1099511627776 = (138866843947 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P05LogPositive.lo = q11EdgeS005G018082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (138866843949 : Int) * 1099511627776 = (138866843949 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P05LogPositive.hi = q11EdgeS005G018082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P05AtanMagnitude : Rat := ((3716923835937311811883 : Rat) / 9822974298975000000000)
def q11EdgeS005G018082P05AtanReduced : Rat := ((3716923835937311811883 : Rat) / 9822974298975000000000)
def q11EdgeS005G018082P05AtanRatio : Rat := ((-2389126627100376376234 : Rat) / 23362872433887311811883)
def q11EdgeS005G018082P05AtanDown : Rat := ((-112437908231 : Rat) / 1099511627776)
def q11EdgeS005G018082P05AtanUp : Rat := ((-56218954115 : Rat) / 549755813888)
def q11EdgeS005G018082P05AtanIndex : Nat := 2
theorem q11EdgeS005G018082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P05AtanArgument = q11EdgeS005G018082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P05AtanArgument = N3.frac (-3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3716923835937311811883 : Int) * 1 < (0 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P05AtanArgument) = N3.frac (3716923835937311811883) (9822974298975000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3716923835937311811883) (9822974298975000000000))
  have hBridge8 : q11EdgeS005G018082P05AtanMagnitude = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3716923835937311811883 : Int) * 9822974298975000000000 = (3716923835937311811883 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P05AtanArgument) = q11EdgeS005G018082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P05AtanMagnitude = q11EdgeS005G018082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P05AtanMagnitude = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3716923835937311811883 : Int) * 1 ≤ (1 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P05AtanReduced = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3716923835937311811883 : Int) * 9822974298975000000000 = (3716923835937311811883 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P05AtanMagnitude = q11EdgeS005G018082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P05AtanIndex_exact : atIdx q11EdgeS005G018082P05AtanReduced = q11EdgeS005G018082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P05AtanReduced = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9822974298975000000000 ≤ (3716923835937311811883 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9822974298975000000000 ≤ (3716923835937311811883 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (3716923835937311811883 : Int) * 8 < (5 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G018082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G018082P05AtanIndex]
theorem q11EdgeS005G018082P05AtanRatio_exact : (q11EdgeS005G018082P05AtanReduced - (q11EdgeS005G018082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P05AtanReduced * ((q11EdgeS005G018082P05AtanIndex : Rat) / 4)) = q11EdgeS005G018082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P05AtanReduced = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G018082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3716923835937311811883 : Int) * 2 - (1 : Int) * 9822974298975000000000) * (9822974298975000000000 : Int) = (-1194563313550188188117 : Int) * 9822974298975000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P05AtanReduced - ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1194563313550188188117) (9822974298975000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3716923835937311811883 : Int) * (1 : Int) * (19645948597950000000000 : Int) = (3716923835937311811883 : Int) * 9822974298975000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P05AtanReduced * ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3716923835937311811883) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 19645948597950000000000 + (3716923835937311811883 : Int) * 1) * (19645948597950000000000 : Int) = (23362872433887311811883 : Int) * 1 * 19645948597950000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P05AtanReduced * ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23362872433887311811883) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9822974298975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23362872433887311811883 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23362872433887311811883 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1194563313550188188117 : Int) * 19645948597950000000000 * (23362872433887311811883 : Int) = (-2389126627100376376234 : Int) * 9822974298975000000000 * (23362872433887311811883 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P05AtanReduced - ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P05AtanReduced * ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2389126627100376376234) (23362872433887311811883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P05AtanRatio = N3.frac (-2389126627100376376234) (23362872433887311811883) := by simp only [q11EdgeS005G018082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (23362872433887311811883 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (23362872433887311811883 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2389126627100376376234 : Int) * 23362872433887311811883 = (-2389126627100376376234 : Int) * 23362872433887311811883 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P05AtanReduced - ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P05AtanReduced * ((q11EdgeS005G018082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P05AtanDown_exact : rdn q11EdgeS005G018082P05AtanRatio = q11EdgeS005G018082P05AtanDown := by
  have hBridge1 : q11EdgeS005G018082P05AtanRatio = N3.frac (-2389126627100376376234) (23362872433887311811883) := by simp only [q11EdgeS005G018082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23362872433887311811883 : Nat) := by decide +kernel
  have hInt3 : (-112437908231 : Int) * 23362872433887311811883 ≤ (-2389126627100376376234 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2389126627100376376234 : Int) * 1099511627776 < ((-112437908231 : Int)+1) * 23362872433887311811883 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P05AtanRatio) = N3.frac (-112437908231) 1099511627776 := root129_rdn_cert (-112437908231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112437908231 : Int) * 1099511627776 = (-112437908231 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P05AtanRatio) = q11EdgeS005G018082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P05AtanUp_exact : rup q11EdgeS005G018082P05AtanRatio = q11EdgeS005G018082P05AtanUp := by
  have hBridge1 : q11EdgeS005G018082P05AtanRatio = N3.frac (-2389126627100376376234) (23362872433887311811883) := by simp only [q11EdgeS005G018082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23362872433887311811883 : Nat) := by decide +kernel
  have hInt3 : ((-112437908230 : Int)-1) * 23362872433887311811883 < (-2389126627100376376234 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2389126627100376376234 : Int) * 1099511627776 ≤ (-112437908230 : Int) * 23362872433887311811883 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P05AtanRatio) = N3.frac (-112437908230) 1099511627776 := root129_rup_cert (-112437908230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P05AtanUp = N3.frac (-56218954115) (549755813888) := by simp only [q11EdgeS005G018082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-112437908230 : Int) * 549755813888 = (-56218954115 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P05AtanRatio) = q11EdgeS005G018082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P05AtanH0 : Rat := ((810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G018082P05AtanH1 : Rat := ((222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G018082P05AtanH2 : Rat := ((110486617604868986420930474156412737247004995007358978046933280423931319263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G018082P05AtanH3 : Rat := ((13047445032538096694540150594928000461115617923325 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G018082P05AtanH4 : Rat := ((1198582133354059629438517 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G018082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P05AtanP1 : Rat := ((12642283207362777549361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P05AtanP2 : Rat := ((159827324695166877889457975311774372791508321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P05AtanP3 : Rat := ((2020582303071426379578351639937940842655245705668931672283219732881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P05AtanP4 : Rat := ((25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P05AtanP5 : Rat := ((322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P05AtanP6 : Rat := ((4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P05AtanH6_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 6 0 = q11EdgeS005G018082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P05AtanH5_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 5 1 = q11EdgeS005G018082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-12642283207362777549361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH6)) = q11EdgeS005G018082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 5 0 q11EdgeS005G018082P05AtanH6 q11EdgeS005G018082P05AtanH5 q11EdgeS005G018082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ab6b0be0fac1ccc : q11EdgeS005G018082P05AtanH4 = N3.frac (1198582133354059629438517) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanH4_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 4 2 = q11EdgeS005G018082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH4 = N3.frac (1198582133354059629438517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab6b0be0fac1ccc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-12642283207362777549361 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1149298473396616140851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH5) = N3.frac (-1149298473396616140851) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1149298473396616140851 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1198582133354059629438517 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH5)) = N3.frac (1198582133354059629438517) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1198582133354059629438517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1198582133354059629438517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH5)) = q11EdgeS005G018082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 4 1 q11EdgeS005G018082P05AtanH5 q11EdgeS005G018082P05AtanH4 q11EdgeS005G018082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_796e1250ac6aeaee : q11EdgeS005G018082P05AtanH3 = N3.frac (13047445032538096694540150594928000461115617923325) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanH3_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 3 3 = q11EdgeS005G018082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH3 = N3.frac (13047445032538096694540150594928000461115617923325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_796e1250ac6aeaee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH4 = N3.frac (1198582133354059629438517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ab6b0be0fac1ccc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-12642283207362777549361 : Int) * (1198582133354059629438517 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-15152814777147081327573271359792387969682137637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH4) = N3.frac (-15152814777147081327573271359792387969682137637) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-15152814777147081327573271359792387969682137637 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13047445032538096694540150594928000461115617923325 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH4)) = N3.frac (13047445032538096694540150594928000461115617923325) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13047445032538096694540150594928000461115617923325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13047445032538096694540150594928000461115617923325 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH4)) = q11EdgeS005G018082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 3 2 q11EdgeS005G018082P05AtanH4 q11EdgeS005G018082P05AtanH3 q11EdgeS005G018082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60130caed6a9c309 : q11EdgeS005G018082P05AtanH2 = N3.frac (110486617604868986420930474156412737247004995007358978046933280423931319263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanH2_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 2 4 = q11EdgeS005G018082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH2 = N3.frac (110486617604868986420930474156412737247004995007358978046933280423931319263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60130caed6a9c309
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH3 = N3.frac (13047445032538096694540150594928000461115617923325) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_796e1250ac6aeaee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-12642283207362777549361 : Int) * (13047445032538096694540150594928000461115617923325 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-164949495233845268563453678078225850025298099161003262945582051500745325 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH3) = N3.frac (-164949495233845268563453678078225850025298099161003262945582051500745325) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-164949495233845268563453678078225850025298099161003262945582051500745325 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110486617604868986420930474156412737247004995007358978046933280423931319263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH3)) = N3.frac (110486617604868986420930474156412737247004995007358978046933280423931319263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110486617604868986420930474156412737247004995007358978046933280423931319263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110486617604868986420930474156412737247004995007358978046933280423931319263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH3)) = q11EdgeS005G018082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 2 3 q11EdgeS005G018082P05AtanH3 q11EdgeS005G018082P05AtanH2 q11EdgeS005G018082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_803b8cf41a6d7ac7 : q11EdgeS005G018082P05AtanH1 = N3.frac (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanH1_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 1 5 = q11EdgeS005G018082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH1 = N3.frac (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_803b8cf41a6d7ac7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH2 = N3.frac (110486617604868986420930474156412737247004995007358978046933280423931319263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_60130caed6a9c309
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-12642283207362777549361 : Int) * (110486617604868986420930474156412737247004995007358978046933280423931319263 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1396803110384347812836320657057421383270541816047967727409121999169556611953646915620606832640943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH2) = N3.frac (-1396803110384347812836320657057421383270541816047967727409121999169556611953646915620606832640943) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1396803110384347812836320657057421383270541816047967727409121999169556611953646915620606832640943 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH2)) = N3.frac (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH2)) = q11EdgeS005G018082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 1 4 q11EdgeS005G018082P05AtanH2 q11EdgeS005G018082P05AtanH1 q11EdgeS005G018082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4d37b29b558fac22 : q11EdgeS005G018082P05AtanH0 = N3.frac (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanH0_exact : hsum (-q11EdgeS005G018082P05AtanDown ^ 2) 0 6 = q11EdgeS005G018082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge8 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (-12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P05AtanH0 = N3.frac (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d37b29b558fac22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P05AtanH1 = N3.frac (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_803b8cf41a6d7ac7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-12642283207362777549361 : Int) * (222881835661311210838640958490745550650013433031400573117030246822163514595013610836790412295699537 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2817735288207184986524478594097934288417665554799920943044469124387830045968897416023194441274339153244189839112042345857 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH1) = N3.frac (-2817735288207184986524478594097934288417665554799920943044469124387830045968897416023194441274339153244189839112042345857) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2817735288207184986524478594097934288417665554799920943044469124387830045968897416023194441274339153244189839112042345857 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH1)) = N3.frac (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P05AtanDown ^ 2)) * q11EdgeS005G018082P05AtanH1)) = q11EdgeS005G018082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P05AtanDown ^ 2) 0 5 q11EdgeS005G018082P05AtanH1 q11EdgeS005G018082P05AtanH0 q11EdgeS005G018082P05AtanH1_exact hBridge33
theorem q11EdgeS005G018082P05AtanP0_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcc794f335981a2b : q11EdgeS005G018082P05AtanP1 = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP1_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP1 = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcc794f335981a2b
  have hBridge2 : q11EdgeS005G018082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP0 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12642283207362777549361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12642283207362777549361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP0 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 0 q11EdgeS005G018082P05AtanP0 q11EdgeS005G018082P05AtanP1 q11EdgeS005G018082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_20b42f9c753c4d58 : q11EdgeS005G018082P05AtanP2 = N3.frac (159827324695166877889457975311774372791508321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP2_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP2 = N3.frac (159827324695166877889457975311774372791508321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20b42f9c753c4d58
  have hBridge2 : q11EdgeS005G018082P05AtanP1 = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcc794f335981a2b
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12642283207362777549361 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (159827324695166877889457975311774372791508321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP1 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (159827324695166877889457975311774372791508321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159827324695166877889457975311774372791508321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (159827324695166877889457975311774372791508321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP1 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 1 q11EdgeS005G018082P05AtanP1 q11EdgeS005G018082P05AtanP2 q11EdgeS005G018082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b89e795d48e57ea : q11EdgeS005G018082P05AtanP3 = N3.frac (2020582303071426379578351639937940842655245705668931672283219732881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP3_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP3 = N3.frac (2020582303071426379578351639937940842655245705668931672283219732881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b89e795d48e57ea
  have hBridge2 : q11EdgeS005G018082P05AtanP2 = N3.frac (159827324695166877889457975311774372791508321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20b42f9c753c4d58
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159827324695166877889457975311774372791508321 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2020582303071426379578351639937940842655245705668931672283219732881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP2 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (2020582303071426379578351639937940842655245705668931672283219732881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2020582303071426379578351639937940842655245705668931672283219732881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2020582303071426379578351639937940842655245705668931672283219732881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP2 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 2 q11EdgeS005G018082P05AtanP2 q11EdgeS005G018082P05AtanP3 q11EdgeS005G018082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a11ee7e73ca5346e : q11EdgeS005G018082P05AtanP4 = N3.frac (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP4_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP4 = N3.frac (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a11ee7e73ca5346e
  have hBridge2 : q11EdgeS005G018082P05AtanP3 = N3.frac (2020582303071426379578351639937940842655245705668931672283219732881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b89e795d48e57ea
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2020582303071426379578351639937940842655245705668931672283219732881 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP3 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP3 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 3 q11EdgeS005G018082P05AtanP3 q11EdgeS005G018082P05AtanP4 q11EdgeS005G018082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5924efa71acdfd02 : q11EdgeS005G018082P05AtanP5 = N3.frac (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP5_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP5 = N3.frac (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5924efa71acdfd02
  have hBridge2 : q11EdgeS005G018082P05AtanP4 = N3.frac (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a11ee7e73ca5346e
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25544773719214300136270660123654503021684443708260260915430470314158354051584246212239041 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP4 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP4 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 4 q11EdgeS005G018082P05AtanP4 q11EdgeS005G018082P05AtanP5 q11EdgeS005G018082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4cd43417a6b67383 : q11EdgeS005G018082P05AtanP6 = N3.frac (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanP6_exact : (q11EdgeS005G018082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P05AtanP6 = N3.frac (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cd43417a6b67383
  have hBridge2 : q11EdgeS005G018082P05AtanP5 = N3.frac (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5924efa71acdfd02
  have hBridge3 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112437908231 : Int) * (-112437908231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12642283207362777549361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P05AtanDown ^ 2) = (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanDown) := pow_two q11EdgeS005G018082P05AtanDown
  have hBridge10 : (q11EdgeS005G018082P05AtanDown ^ 2) = N3.frac (12642283207362777549361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322944263826304950255870219409904865450437125379734555687324294716478490256061955098862104124595012978708802801 : Int) * (12642283207362777549361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P05AtanP5 * (q11EdgeS005G018082P05AtanDown ^ 2)) = N3.frac (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P05AtanP5 * (q11EdgeS005G018082P05AtanDown ^ 2)) = q11EdgeS005G018082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P05AtanDown ^ 2) 5 q11EdgeS005G018082P05AtanP5 q11EdgeS005G018082P05AtanP6 q11EdgeS005G018082P05AtanP5_exact hBridge19
def q11EdgeS005G018082P05AtanSeries : QI := ⟨((-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989 : Rat) / (4095 * 2 ^ 520)), ((-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G018082P05AtanShifted : QI := ⟨((484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Rat) / (390529632568359375 * 2 ^ 520)), ((96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G018082P05AtanPositive : QI := ⟨((484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Rat) / (390529632568359375 * 2 ^ 520)), ((96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS005G018082P05AtanValue : QI := ⟨((-99434381517 : Rat) / 274877906944), ((-198868763033 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a23aafd6c8b8bfed : q11EdgeS005G018082P05AtanSeries.lo = N3.frac (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_392d25863a893019 : q11EdgeS005G018082P05AtanSeries.hi = N3.frac (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanSeries_exact : atser q11EdgeS005G018082P05AtanRatio = q11EdgeS005G018082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P05AtanRatio q11EdgeS005G018082P05AtanDown q11EdgeS005G018082P05AtanUp q11EdgeS005G018082P05AtanH0 q11EdgeS005G018082P05AtanP6 q11EdgeS005G018082P05AtanSeries
    q11EdgeS005G018082P05AtanDown_exact q11EdgeS005G018082P05AtanUp_exact q11EdgeS005G018082P05AtanH0_exact q11EdgeS005G018082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05AtanDown = N3.frac (-112437908231) (1099511627776) := by simp only [q11EdgeS005G018082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P05AtanUp = N3.frac (-56218954115) (549755813888) := by simp only [q11EdgeS005G018082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P05AtanH0 = N3.frac (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d37b29b558fac22
  have hBridge7 : q11EdgeS005G018082P05AtanP6 = N3.frac (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cd43417a6b67383
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-112437908231 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-112437908231 : Int) * (810590976309169020755090060586850806125439659186405485598613228185916170889336078892315091841969077749065309332303418067583 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-91141153807127041439528950558404560944420557074128976112491866251630705029114083695011500427663655918289109296731159604530524709975673 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) = N3.frac (-91141153807127041439528950558404560944420557074128976112491866251630705029114083695011500427663655918289109296731159604530524709975673) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082P05AtanDown) = N3.frac (112437908231) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-112437908231) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (112437908231 : Int) * (4082752843485429566091857578838933338053642423615831689234939872502190536149446971896895677228404580870669935209174831157184992560161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) = N3.frac (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat)) = N3.frac (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-91141153807127041439528950558404560944420557074128976112491866251630705029114083695011500427663655918289109296731159604530524709975673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) - (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat))) = N3.frac (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-91141153807127041439528950558404560944420557074128976112491866251630705029114083695011500427663655918289109296731159604530524709975673 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (459056189545669035737850431765813834194001946981805310672939879983204139850048206727543992149987950690476404254539915454886485729769800264585191 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1432377622869607901122737171029390753167089022507076859169759832043589694780357465730006251193327481725578926622331240939099175437025147654993062070703132798659 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) + (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat))) = N3.frac (-1432377622869607901122737171029390753167089022507076859169759832043589694780357465730006251193327481725578926622331240939099175437025147654993062070703132798659) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-56218954115 : Int) * 1099511627776 - (-112437908231 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082P05AtanUp - q11EdgeS005G018082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1432377622869607901122737171029390753167089022507076859169759832043589694780357465730006251193327481725578926622331240939099175437025147654993062070703132798659 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) + (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P05AtanUp - q11EdgeS005G018082P05AtanDown)) = N3.frac (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082P05AtanSeries.lo = N3.frac (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23aafd6c8b8bfed
  have hBridge53 : q11EdgeS005G018082P05AtanSeries.hi = N3.frac (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_392d25863a893019
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) - (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat))) = q11EdgeS005G018082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082P05AtanDown * q11EdgeS005G018082P05AtanH0) + (((-q11EdgeS005G018082P05AtanDown) * q11EdgeS005G018082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P05AtanUp - q11EdgeS005G018082P05AtanDown)) = q11EdgeS005G018082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_edb13e85ace47280 : q11EdgeS005G018082P05AtanShifted.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7f9a3b7dc3875d3 : q11EdgeS005G018082P05AtanShifted.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanShifted_exact : atanS q11EdgeS005G018082P05AtanReduced = q11EdgeS005G018082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P05AtanReduced q11EdgeS005G018082P05AtanRatio q11EdgeS005G018082P05AtanIndex q11EdgeS005G018082P05AtanSeries q11EdgeS005G018082P05AtanShifted
    q11EdgeS005G018082P05AtanIndex_exact q11EdgeS005G018082P05AtanRatio_exact q11EdgeS005G018082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P05AtanSeries.lo = N3.frac (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a23aafd6c8b8bfed
  have hBridge9 : q11EdgeS005G018082P05AtanSeries.hi = N3.frac (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_392d25863a893019
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1432377622869897106522150942521905598939101485222619080396358369389313646904746884338111781563565834440633419031266241073779535583761726141002817044869821468989 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G018082P05AtanSeries.lo) = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1432377622856824340809193182841883112511086006485036349775546775180821447030691568459539310978934828233533927000431749656157015316268288194586376542373874527939 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G018082P05AtanSeries.hi) = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P05AtanShifted.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb13e85ace47280
  have hBridge21 : q11EdgeS005G018082P05AtanShifted.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f9a3b7dc3875d3
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G018082P05AtanSeries.lo) = q11EdgeS005G018082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G018082P05AtanSeries.hi) = q11EdgeS005G018082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b0f538839817fd74 : q11EdgeS005G018082P05AtanPositive.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edd2f43bba516c4f : q11EdgeS005G018082P05AtanPositive.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P05AtanPositive_exact : atanP q11EdgeS005G018082P05AtanMagnitude = q11EdgeS005G018082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P05AtanMagnitude q11EdgeS005G018082P05AtanReduced q11EdgeS005G018082P05AtanShifted q11EdgeS005G018082P05AtanPositive
    q11EdgeS005G018082P05AtanReduced_exact q11EdgeS005G018082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05AtanMagnitude = N3.frac (3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3716923835937311811883 : Int) * 1 ≤ (1 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P05AtanShifted.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb13e85ace47280
  have hBridge10 : q11EdgeS005G018082P05AtanShifted.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7f9a3b7dc3875d3
  have hBridge11 : q11EdgeS005G018082P05AtanPositive.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0f538839817fd74
  have hBridge12 : q11EdgeS005G018082P05AtanPositive.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd2f43bba516c4f
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P05AtanShifted.lo = q11EdgeS005G018082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt19 : (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P05AtanShifted.hi = q11EdgeS005G018082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P05AtanValue_exact : atanI q11EdgeS005G018082P05AtanArgument = q11EdgeS005G018082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P05AtanArgument q11EdgeS005G018082P05AtanMagnitude q11EdgeS005G018082P05AtanPositive q11EdgeS005G018082P05AtanValue
    q11EdgeS005G018082P05AtanMagnitude_exact q11EdgeS005G018082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05AtanArgument = N3.frac (-3716923835937311811883) (9822974298975000000000) := by simp only [q11EdgeS005G018082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9822974298975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3716923835937311811883 : Int) * 1 < (0 : Int) * 9822974298975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P05AtanPositive.lo = N3.frac (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0f538839817fd74
  have hBridge10 : q11EdgeS005G018082P05AtanPositive.hi = N3.frac (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd2f43bba516c4f
  have hBridge11 : (-q11EdgeS005G018082P05AtanPositive.hi) = N3.frac (-96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321) (((78105926513671875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt13 : (-397737526068 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (-96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60727948550017795607559243451261028586411107425770163177612976599905153373710957155546818950690417951116282220985896906705691097026103634877629309051094341269856703326715904 rfl
  have hInt14 : (-96979172772353296679544347577296459693589921542386641496079198232627015597626256729632997687905973301289334048497124262942338633285432241170998985982616549589653118217693321 : Int) * 1099511627776 < ((-397737526068 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 207362742236676223546520992718919341980131876145156843081068586447168204551831888889393001610801132519541337209061272908949202214081910056189977100518800058730143296673284095 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P05AtanPositive.hi)) = N3.frac (-397737526068) 1099511627776 := root129_rdn_cert (-397737526068 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P05AtanPositive.lo) = N3.frac (-484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883) (((390529632568359375 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((-397737526066 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (-484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 333965128313502622783672044288411568491223210584742381426756654281709193097479238556018614724067761742358726029502906979515352982110029313349053041369669279600711195575713791 rfl
  have hInt19 : (-484895863860519767305896878945486137024292598527696501392027502566644635931495381261379970448212336163026600271869393247414851119206216324106085192047122934901214607380460883 : Int) * 1099511627776 ≤ (-397737526066 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1006488325619967472986729136562490284341491707269892649866651160953657596530234991668680488083389990610929371120732942098759113573430039141988979006479802720399288804424286208 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P05AtanPositive.lo)) = N3.frac (-397737526066) 1099511627776 := root129_rup_cert (-397737526066 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P05AtanValue.lo = N3.frac (-99434381517) (274877906944) := by simp only [q11EdgeS005G018082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P05AtanValue.hi = N3.frac (-198868763033) (549755813888) := by simp only [q11EdgeS005G018082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-397737526068 : Int) * 274877906944 = (-99434381517 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P05AtanPositive.hi)) = q11EdgeS005G018082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-397737526066 : Int) * 549755813888 = (-198868763033 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P05AtanPositive.lo)) = q11EdgeS005G018082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P05 : EV := ⟨⟨((-3967729873 : Rat) / 549755813888), ((-7935459743 : Rat) / 1099511627776)⟩, ⟨((138866843947 : Rat) / 2199023255552), ((138866843949 : Rat) / 2199023255552)⟩, ⟨((-99434381517 : Rat) / 274877906944), ((-198868763033 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G018082P05AtU_exact : edge q11EdgeS005G018082P05U q11EdgeS005G018082Y = q11EdgeS005G018082P05 := by
  refine q11Edge082_exact q11EdgeS005G018082P05U q11EdgeS005G018082Y q11EdgeS005G018082P05LogArgument q11EdgeS005G018082P05AtanArgument q11EdgeS005G018082P05LogValue q11EdgeS005G018082P05AtanValue q11EdgeS005G018082P05
    q11EdgeS005G018082P05LogArgument_exact q11EdgeS005G018082P05AtanArgument_exact q11EdgeS005G018082P05LogValue_exact q11EdgeS005G018082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P05U = N3.frac (-3716923835937311811883) (9859953019837409102500) := by simp only [q11EdgeS005G018082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (9859953019837409102500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3716923835937311811883 : Int) * 1 < (0 : Int) * 9859953019837409102500 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P05LogValue.lo = N3.frac (138866843947) (1099511627776) := by simp only [q11EdgeS005G018082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P05LogValue.hi = N3.frac (138866843949) (1099511627776) := by simp only [q11EdgeS005G018082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (138866843947 : Int) * (2199023255552 : Int) = (138866843947 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) = N3.frac (138866843947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (138866843949 : Int) * (2199023255552 : Int) = (138866843949 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) = N3.frac (138866843949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P05AtanValue.lo = N3.frac (-99434381517) (274877906944) := by simp only [q11EdgeS005G018082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P05AtanValue.hi = N3.frac (-198868763033) (549755813888) := by simp only [q11EdgeS005G018082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((138866843949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2060156411603 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2060156411603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3716923835937311811883 : Int) * (-2060156411603 : Int) * (21682265989272633002296428462080000 : Int) = (7657444472046270196426987454478449 : Int) * 9859953019837409102500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) - (1 : Rat))) = N3.frac (7657444472046270196426987454478449) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-99434381517 : Int) * (8469635152059622266522042368 : Int) = (-3052316793987393037640859375 : Int) * 3943981207934963641 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.lo) = N3.frac (-3052316793987393037640859375) (8469635152059622266522042368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8469635152059622266522042368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7657444472046270196426987454478449 : Int) * 8469635152059622266522042368 + (-3052316793987393037640859375 : Int) * 21682265989272633002296428462080000) * (21682265989272633002296428462080000 : Int) = (-156486520561455979933612545521551 : Int) * 21682265989272633002296428462080000 * 8469635152059622266522042368 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.lo)) = N3.frac (-156486520561455979933612545521551) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((138866843947 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2060156411605 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2060156411605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9859953019837409102500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4336453197854526600459285692416000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3716923835937311811883 : Int) * (-2060156411605 : Int) * (4336453197854526600459285692416000 : Int) = (1531488894410740808819772415620443 : Int) * 9859953019837409102500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) - (1 : Rat))) = N3.frac (1531488894410740808819772415620443) (4336453197854526600459285692416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-198868763033 : Int) * (16939270304119244533044084736 : Int) = (-6104633587944089280597421875 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.hi) = N3.frac (-6104633587944089280597421875) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4336453197854526600459285692416000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4336453197854526600459285692416000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1531488894410740808819772415620443 : Int) * 16939270304119244533044084736 + (-6104633587944089280597421875 : Int) * 4336453197854526600459285692416000) * (4336453197854526600459285692416000 : Int) = (-31297304102946047013167584379557 : Int) * 4336453197854526600459285692416000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.hi)) = N3.frac (-31297304102946047013167584379557) (4336453197854526600459285692416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21682265989272633002296428462080000 : Nat) := by decide +kernel
  have hInt79 : (-7935459746 : Int) * 21682265989272633002296428462080000 ≤ (-156486520561455979933612545521551 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-156486520561455979933612545521551 : Int) * 1099511627776 < ((-7935459746 : Int)+1) * 21682265989272633002296428462080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.lo))) = N3.frac (-7935459746) 1099511627776 := root129_rdn_cert (-7935459746 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4336453197854526600459285692416000 : Nat) := by decide +kernel
  have hInt83 : ((-7935459743 : Int)-1) * 4336453197854526600459285692416000 < (-31297304102946047013167584379557 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-31297304102946047013167584379557 : Int) * 1099511627776 ≤ (-7935459743 : Int) * 4336453197854526600459285692416000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.hi))) = N3.frac (-7935459743) 1099511627776 := root129_rup_cert (-7935459743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P05.g.lo = N3.frac (-3967729873) (549755813888) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-7935459746 : Int) * 549755813888 = (-3967729873 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.lo))) = q11EdgeS005G018082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P05.g.hi = N3.frac (-7935459743) (1099511627776) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-7935459743 : Int) * 1099511627776 = (-7935459743 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P05AtanValue.hi))) = q11EdgeS005G018082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P05.l.lo = N3.frac (138866843947) (2199023255552) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (138866843947 : Int) * 2199023255552 = (138866843947 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.lo) = q11EdgeS005G018082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P05.l.hi = N3.frac (138866843949) (2199023255552) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (138866843949 : Int) * 2199023255552 = (138866843949 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P05LogValue.hi) = q11EdgeS005G018082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P05.a.lo = N3.frac (-99434381517) (274877906944) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-99434381517 : Int) * 274877906944 = (-99434381517 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P05AtanValue.lo = q11EdgeS005G018082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P05.a.hi = N3.frac (-198868763033) (549755813888) := by simp only [q11EdgeS005G018082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-198868763033 : Int) * 549755813888 = (-198868763033 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P05AtanValue.hi = q11EdgeS005G018082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P05_exact : edge (q11EdgeS005G018082X - pinnedEdge 5) q11EdgeS005G018082Y = q11EdgeS005G018082P05 := by
  rw [q11EdgeS005G018082P05U_exact]
  exact q11EdgeS005G018082P05AtU_exact

end Li2Lean.P0.Q11Data
end
