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

def q11EdgeS005G018082F04U : Rat := ((98560647291377524228109 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082F04LogArgument : Rat := ((10100164490808617274006261378348247296265715881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082F04AtanArgument : Rat := ((98560647291377524228109 : Rat) / 19645948597950000000000)
theorem q11EdgeS005G018082F04U_exact : q11EdgeS005G018082X + frequencyEdge 4 = q11EdgeS005G018082F04U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 2 + (9 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (98560647291377524228109 : Int) * 19719906039674818205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X + frequencyEdge 4) = N3.frac (98560647291377524228109) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082F04U = N3.frac (98560647291377524228109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98560647291377524228109 : Int) * 19719906039674818205000 = (98560647291377524228109 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X + frequencyEdge 4) = q11EdgeS005G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082F04LogArgument_exact : q11EdgeS005G018082F04U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082F04LogArgument := by
  have hBridge1 : q11EdgeS005G018082F04U = N3.frac (98560647291377524228109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (98560647291377524228109 : Int) * (98560647291377524228109 : Int) * (388874694213603372713468659599799422025000000 : Int) = (9714201194495323703262058878348247296265715881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04U * q11EdgeS005G018082F04U) = N3.frac (9714201194495323703262058878348247296265715881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04U ^ 2) = (q11EdgeS005G018082F04U * q11EdgeS005G018082F04U) := pow_two q11EdgeS005G018082F04U
  have hBridge8 : (q11EdgeS005G018082F04U ^ 2) = N3.frac (9714201194495323703262058878348247296265715881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9714201194495323703262058878348247296265715881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082F04U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082F04LogArgument = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 = (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082F04U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082F04AtanArgument_exact : q11EdgeS005G018082F04U / q11EdgeS005G018082Y = q11EdgeS005G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G018082F04U = N3.frac (98560647291377524228109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (98560647291377524228109 : Int) * 3943981207934963641 * (19645948597950000000000 : Int) = (98560647291377524228109 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04U / q11EdgeS005G018082Y) = N3.frac (98560647291377524228109) (19645948597950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082F04AtanArgument = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (98560647291377524228109 : Int) * 19645948597950000000000 = (98560647291377524228109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F04U / q11EdgeS005G018082Y) = q11EdgeS005G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082F04LogK : Int := 5
def q11EdgeS005G018082F04LogDown : Rat := ((892418597923 : Rat) / 1099511627776)
def q11EdgeS005G018082F04LogUp : Rat := ((223104649481 : Rat) / 274877906944)
def q11EdgeS005G018082F04LogY : Rat := ((-207093029853 : Rat) / 1991930225699)
theorem q11EdgeS005G018082F04LogK_exact : logRed q11EdgeS005G018082F04LogArgument = q11EdgeS005G018082F04LogK := by
  have hBridge1 : q11EdgeS005G018082F04LogArgument = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (136852530114636320945229635395726503211546521 : Int) * 10100164490808617274006261378348247296265715881 + (-3554443335368913548701366237640678501140952528 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082F04LogArgument.num = (10100164490808617274006261378348247296265715881 : Int) ∧ q11EdgeS005G018082F04LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (136852530114636320945229635395726503211546521) (-3554443335368913548701366237640678501140952528) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 10100164490808617274006261378348247296265715881 := by decide +kernel
  have hInt6 : (10100164490808617274006261378348247296265715881 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10100164490808617274006261378348247296265715881 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6221995107417653963415498553596790752400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10100164490808617274006261378348247296265715881 : Int) * 1 * (6221995107417653963415498553596790752400000000 : Int) = (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F04LogArgument / pow2z (4 : Int)) = N3.frac (10100164490808617274006261378348247296265715881) (6221995107417653963415498553596790752400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (6221995107417653963415498553596790752400000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6221995107417653963415498553596790752400000000 < (10100164490808617274006261378348247296265715881 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G018082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10100164490808617274006261378348247296265715881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G018082F04LogArgument (4) he hBridge42
theorem q11EdgeS005G018082F04LogDown_exact : rdn (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK) = q11EdgeS005G018082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogArgument = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12443990214835307926830997107193581504800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10100164490808617274006261378348247296265715881 : Int) * 1 * (12443990214835307926830997107193581504800000000 : Int) = (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK) = N3.frac (10100164490808617274006261378348247296265715881) (12443990214835307926830997107193581504800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12443990214835307926830997107193581504800000000 : Nat) := by decide +kernel
  have hInt17 : (892418597923 : Int) * 12443990214835307926830997107193581504800000000 ≤ (10100164490808617274006261378348247296265715881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10100164490808617274006261378348247296265715881 : Int) * 1099511627776 < ((892418597923 : Int)+1) * 12443990214835307926830997107193581504800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK)) = N3.frac (892418597923) 1099511627776 := root129_rdn_cert (892418597923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F04LogDown = N3.frac (892418597923) (1099511627776) := by simp only [q11EdgeS005G018082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (892418597923 : Int) * 1099511627776 = (892418597923 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK)) = q11EdgeS005G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F04LogUp_exact : rup (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK) = q11EdgeS005G018082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G018082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogArgument = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12443990214835307926830997107193581504800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10100164490808617274006261378348247296265715881 : Int) * 1 * (12443990214835307926830997107193581504800000000 : Int) = (10100164490808617274006261378348247296265715881 : Int) * 388874694213603372713468659599799422025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK) = N3.frac (10100164490808617274006261378348247296265715881) (12443990214835307926830997107193581504800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12443990214835307926830997107193581504800000000 : Nat) := by decide +kernel
  have hInt17 : ((892418597924 : Int)-1) * 12443990214835307926830997107193581504800000000 < (10100164490808617274006261378348247296265715881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10100164490808617274006261378348247296265715881 : Int) * 1099511627776 ≤ (892418597924 : Int) * 12443990214835307926830997107193581504800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK)) = N3.frac (892418597924) 1099511627776 := root129_rup_cert (892418597924 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082F04LogUp = N3.frac (223104649481) (274877906944) := by simp only [q11EdgeS005G018082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (892418597924 : Int) * 274877906944 = (223104649481 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082F04LogArgument / pow2z q11EdgeS005G018082F04LogK)) = q11EdgeS005G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082F04LogY_exact : logCoordinate q11EdgeS005G018082F04LogDown = q11EdgeS005G018082F04LogY := by
  have hBridge1 : q11EdgeS005G018082F04LogDown = N3.frac (892418597923) (1099511627776) := by simp only [q11EdgeS005G018082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((892418597923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-207093029853 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082F04LogDown - (1 : Rat)) = N3.frac (-207093029853) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((892418597923 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1991930225699 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082F04LogDown + (1 : Rat)) = N3.frac (1991930225699) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-207093029853 : Int) * 1099511627776 * (1991930225699 : Int) = (-207093029853 : Int) * 1099511627776 * (1991930225699 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082F04LogDown - (1 : Rat)) / (q11EdgeS005G018082F04LogDown + (1 : Rat))) = N3.frac (-207093029853) (1991930225699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082F04LogDown = ((q11EdgeS005G018082F04LogDown - (1 : Rat)) / (q11EdgeS005G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082F04LogDown = N3.frac (-207093029853) (1991930225699) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-207093029853 : Int) * 1991930225699 = (-207093029853 : Int) * 1991930225699 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082F04LogDown = q11EdgeS005G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082F04LogH0 : Rat := ((379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452 : Rat) / 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385)
def q11EdgeS005G018082F04LogH1 : Rat := ((96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089 : Rat) / 286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155)
def q11EdgeS005G018082F04LogH2 : Rat := ((4847343974452505349267515618793957113956548421975276298672490555771781197152 : Rat) / 24049467213992659434825205999480237630271879850704069427478580961083908383385)
def q11EdgeS005G018082F04LogH3 : Rat := ((174645346815735395125242182404337150892207086708455 : Rat) / 1212236096815778588290647252766501529722705052864477)
def q11EdgeS005G018082F04LogH4 : Rat := ((44031633971709219823239092 : Rat) / 392810816381273638923821499)
def q11EdgeS005G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F04LogP1 : Rat := ((42887523013695549201609 : Rat) / 3967786024053269080038601)
def q11EdgeS005G018082F04LogP2 : Rat := ((1839339630250265362950843316947692917328188881 : Rat) / 15743325932672449198579834451513006879515650037201)
def q11EdgeS005G018082F04LogP3 : Rat := ((78884720722360517914219455681412278586586028254960344270609501109529 : Rat) / 62466148607773141389156379219429188650056830781049530980463846652165995801)
def q11EdgeS005G018082F04LogP4 : Rat := ((3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161 : Rat) / 247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401)
def q11EdgeS005G018082F04LogP5 : Rat := ((145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049 : Rat) / 983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001)
def q11EdgeS005G018082F04LogP6 : Rat := ((6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841 : Rat) / 3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601)
theorem q11EdgeS005G018082F04LogH6_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 6 0 = q11EdgeS005G018082F04LogH6 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082F04LogH5_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 5 1 = q11EdgeS005G018082F04LogH5 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3967786024053269080038601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH6)) = q11EdgeS005G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 5 0 q11EdgeS005G018082F04LogH6 q11EdgeS005G018082F04LogH5 q11EdgeS005G018082F04LogH6_exact hBridge32
theorem q11EdgeS005G018082F04LogH4_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 4 2 = q11EdgeS005G018082F04LogH4 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH4 = N3.frac (44031633971709219823239092) (392810816381273638923821499) := by simp only [q11EdgeS005G018082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43645646264585959880424611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (1 : Int) * (43645646264585959880424611 : Int) = (42887523013695549201609 : Int) * 3967786024053269080038601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH5) = N3.frac (42887523013695549201609) (43645646264585959880424611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43645646264585959880424611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (392810816381273638923821499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43645646264585959880424611 + (42887523013695549201609 : Int) * 9) * (392810816381273638923821499 : Int) = (44031633971709219823239092 : Int) * 9 * 43645646264585959880424611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH5)) = N3.frac (44031633971709219823239092) (392810816381273638923821499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392810816381273638923821499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392810816381273638923821499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44031633971709219823239092 : Int) * 392810816381273638923821499 = (44031633971709219823239092 : Int) * 392810816381273638923821499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH5)) = q11EdgeS005G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 4 1 q11EdgeS005G018082F04LogH5 q11EdgeS005G018082F04LogH4 q11EdgeS005G018082F04LogH5_exact hBridge32
theorem q11EdgeS005G018082F04LogH3_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 3 3 = q11EdgeS005G018082F04LogH3 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH3 = N3.frac (174645346815735395125242182404337150892207086708455) (1212236096815778588290647252766501529722705052864477) := by simp only [q11EdgeS005G018082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH4 = N3.frac (44031633971709219823239092) (392810816381273638923821499) := by simp only [q11EdgeS005G018082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (392810816381273638923821499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (173176585259396941184378178966643075674672150409211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (44031633971709219823239092 : Int) * (173176585259396941184378178966643075674672150409211 : Int) = (209823079476921991552000491099153602504990899892 : Int) * 3967786024053269080038601 * 392810816381273638923821499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH4) = N3.frac (209823079476921991552000491099153602504990899892) (173176585259396941184378178966643075674672150409211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (173176585259396941184378178966643075674672150409211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1212236096815778588290647252766501529722705052864477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 173176585259396941184378178966643075674672150409211 + (209823079476921991552000491099153602504990899892 : Int) * 7) * (1212236096815778588290647252766501529722705052864477 : Int) = (174645346815735395125242182404337150892207086708455 : Int) * 7 * 173176585259396941184378178966643075674672150409211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH4)) = N3.frac (174645346815735395125242182404337150892207086708455) (1212236096815778588290647252766501529722705052864477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1212236096815778588290647252766501529722705052864477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1212236096815778588290647252766501529722705052864477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174645346815735395125242182404337150892207086708455 : Int) * 1212236096815778588290647252766501529722705052864477 = (174645346815735395125242182404337150892207086708455 : Int) * 1212236096815778588290647252766501529722705052864477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH4)) = q11EdgeS005G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 3 2 q11EdgeS005G018082F04LogH4 q11EdgeS005G018082F04LogH3 q11EdgeS005G018082F04LogH4_exact hBridge32
theorem q11EdgeS005G018082F04LogH2_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 2 4 = q11EdgeS005G018082F04LogH2 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH2 = N3.frac (4847343974452505349267515618793957113956548421975276298672490555771781197152) (24049467213992659434825205999480237630271879850704069427478580961083908383385) := by simp only [q11EdgeS005G018082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH3 = N3.frac (174645346815735395125242182404337150892207086708455) (1212236096815778588290647252766501529722705052864477) := by simp only [q11EdgeS005G018082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1212236096815778588290647252766501529722705052864477 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4809893442798531886965041199896047526054375970140813885495716192216781676677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (174645346815735395125242182404337150892207086708455 : Int) * (4809893442798531886965041199896047526054375970140813885495716192216781676677 : Int) = (7490106330794692460494883779581917580434490366892482635354872710999904095 : Int) * 3967786024053269080038601 * 1212236096815778588290647252766501529722705052864477 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH3) = N3.frac (7490106330794692460494883779581917580434490366892482635354872710999904095) (4809893442798531886965041199896047526054375970140813885495716192216781676677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4809893442798531886965041199896047526054375970140813885495716192216781676677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24049467213992659434825205999480237630271879850704069427478580961083908383385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4809893442798531886965041199896047526054375970140813885495716192216781676677 + (7490106330794692460494883779581917580434490366892482635354872710999904095 : Int) * 5) * (24049467213992659434825205999480237630271879850704069427478580961083908383385 : Int) = (4847343974452505349267515618793957113956548421975276298672490555771781197152 : Int) * 5 * 4809893442798531886965041199896047526054375970140813885495716192216781676677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH3)) = N3.frac (4847343974452505349267515618793957113956548421975276298672490555771781197152) (24049467213992659434825205999480237630271879850704069427478580961083908383385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24049467213992659434825205999480237630271879850704069427478580961083908383385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24049467213992659434825205999480237630271879850704069427478580961083908383385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4847343974452505349267515618793957113956548421975276298672490555771781197152 : Int) * 24049467213992659434825205999480237630271879850704069427478580961083908383385 = (4847343974452505349267515618793957113956548421975276298672490555771781197152 : Int) * 24049467213992659434825205999480237630271879850704069427478580961083908383385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH3)) = q11EdgeS005G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 2 3 q11EdgeS005G018082F04LogH3 q11EdgeS005G018082F04LogH2 q11EdgeS005G018082F04LogH3_exact hBridge32
theorem q11EdgeS005G018082F04LogH1_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 1 5 = q11EdgeS005G018082F04LogH1 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH1 = N3.frac (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089) (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155) := by simp only [q11EdgeS005G018082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH2 = N3.frac (4847343974452505349267515618793957113956548421975276298672490555771781197152) (24049467213992659434825205999480237630271879850704069427478580961083908383385) := by simp only [q11EdgeS005G018082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24049467213992659434825205999480237630271879850704069427478580961083908383385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (4847343974452505349267515618793957113956548421975276298672490555771781197152 : Int) * (95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385 : Int) = (207890576259630273473570815782935593211757608395599760262372152320966257501495745157466911824617568 : Int) * 3967786024053269080038601 * 24049467213992659434825205999480237630271879850704069427478580961083908383385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH2) = N3.frac (207890576259630273473570815782935593211757608395599760262372152320966257501495745157466911824617568) (95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385 + (207890576259630273473570815782935593211757608395599760262372152320966257501495745157466911824617568 : Int) * 3) * (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 : Int) = (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089 : Int) * 3 * 95423139897607384337999076826432427464838124705362713076558863061516158086363993117306006183307044385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH2)) = N3.frac (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089) (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089 : Int) * 286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 = (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089 : Int) * 286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH2)) = q11EdgeS005G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 1 4 q11EdgeS005G018082F04LogH2 q11EdgeS005G018082F04LogH1 q11EdgeS005G018082F04LogH2_exact hBridge32
theorem q11EdgeS005G018082F04LogH0_exact : hsum (q11EdgeS005G018082F04LogY ^ 2) 0 6 = q11EdgeS005G018082F04LogH0 := by
  have hBridge1 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge8 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082F04LogH0 = N3.frac (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452) (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385) := by simp only [q11EdgeS005G018082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082F04LogH1 = N3.frac (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089) (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155) := by simp only [q11EdgeS005G018082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42887523013695549201609 : Int) * (96046811626386275158419789273781234244473397530549512357345979518479056858868480352778406918780897089 : Int) * (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) = (1373069948006240872342633975226059171870280354684336554578205653902997828451173872843431857373068089802175061278284914072067 : Int) * 3967786024053269080038601 * 286269419692822153013997230479297282394514374116088139229676589184548474259091979351918018549921133155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH1) = N3.frac (1373069948006240872342633975226059171870280354684336554578205653902997828451173872843431857373068089802175061278284914072067) (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 + (1373069948006240872342633975226059171870280354684336554578205653902997828451173872843431857373068089802175061278284914072067 : Int) * 1) * (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) = (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452 : Int) * 1 * 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH1)) = N3.frac (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452) (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452 : Int) * 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 = (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452 : Int) * 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082F04LogY ^ 2) * q11EdgeS005G018082F04LogH1)) = q11EdgeS005G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 0 5 q11EdgeS005G018082F04LogH1 q11EdgeS005G018082F04LogH0 q11EdgeS005G018082F04LogH1_exact hBridge32
theorem q11EdgeS005G018082F04LogP0_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F04LogP0 := by
  have hBridge1 : q11EdgeS005G018082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082F04LogP1_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F04LogP1 := by
  have hBridge1 : q11EdgeS005G018082F04LogP1 = N3.frac (42887523013695549201609) (3967786024053269080038601) := by simp only [q11EdgeS005G018082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42887523013695549201609 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP0 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42887523013695549201609 : Int) * 3967786024053269080038601 = (42887523013695549201609 : Int) * 3967786024053269080038601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP0 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 0 q11EdgeS005G018082F04LogP0 q11EdgeS005G018082F04LogP1 q11EdgeS005G018082F04LogP0_exact hBridge19
theorem q11EdgeS005G018082F04LogP2_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F04LogP2 := by
  have hBridge1 : q11EdgeS005G018082F04LogP2 = N3.frac (1839339630250265362950843316947692917328188881) (15743325932672449198579834451513006879515650037201) := by simp only [q11EdgeS005G018082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP1 = N3.frac (42887523013695549201609) (3967786024053269080038601) := by simp only [q11EdgeS005G018082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15743325932672449198579834451513006879515650037201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42887523013695549201609 : Int) * (42887523013695549201609 : Int) * (15743325932672449198579834451513006879515650037201 : Int) = (1839339630250265362950843316947692917328188881 : Int) * 3967786024053269080038601 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP1 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (1839339630250265362950843316947692917328188881) (15743325932672449198579834451513006879515650037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15743325932672449198579834451513006879515650037201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15743325932672449198579834451513006879515650037201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1839339630250265362950843316947692917328188881 : Int) * 15743325932672449198579834451513006879515650037201 = (1839339630250265362950843316947692917328188881 : Int) * 15743325932672449198579834451513006879515650037201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP1 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 1 q11EdgeS005G018082F04LogP1 q11EdgeS005G018082F04LogP2 q11EdgeS005G018082F04LogP1_exact hBridge19
theorem q11EdgeS005G018082F04LogP3_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F04LogP3 := by
  have hBridge1 : q11EdgeS005G018082F04LogP3 = N3.frac (78884720722360517914219455681412278586586028254960344270609501109529) (62466148607773141389156379219429188650056830781049530980463846652165995801) := by simp only [q11EdgeS005G018082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP2 = N3.frac (1839339630250265362950843316947692917328188881) (15743325932672449198579834451513006879515650037201) := by simp only [q11EdgeS005G018082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (15743325932672449198579834451513006879515650037201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62466148607773141389156379219429188650056830781049530980463846652165995801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1839339630250265362950843316947692917328188881 : Int) * (42887523013695549201609 : Int) * (62466148607773141389156379219429188650056830781049530980463846652165995801 : Int) = (78884720722360517914219455681412278586586028254960344270609501109529 : Int) * 15743325932672449198579834451513006879515650037201 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP2 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (78884720722360517914219455681412278586586028254960344270609501109529) (62466148607773141389156379219429188650056830781049530980463846652165995801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62466148607773141389156379219429188650056830781049530980463846652165995801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62466148607773141389156379219429188650056830781049530980463846652165995801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78884720722360517914219455681412278586586028254960344270609501109529 : Int) * 62466148607773141389156379219429188650056830781049530980463846652165995801 = (78884720722360517914219455681412278586586028254960344270609501109529 : Int) * 62466148607773141389156379219429188650056830781049530980463846652165995801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP2 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 2 q11EdgeS005G018082F04LogP2 q11EdgeS005G018082F04LogP3 q11EdgeS005G018082F04LogP2_exact hBridge19
theorem q11EdgeS005G018082F04LogP4_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F04LogP4 := by
  have hBridge1 : q11EdgeS005G018082F04LogP4 = N3.frac (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161) (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401) := by simp only [q11EdgeS005G018082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP3 = N3.frac (78884720722360517914219455681412278586586028254960344270609501109529) (62466148607773141389156379219429188650056830781049530980463846652165995801) := by simp only [q11EdgeS005G018082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (62466148607773141389156379219429188650056830781049530980463846652165995801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78884720722360517914219455681412278586586028254960344270609501109529 : Int) * (42887523013695549201609 : Int) * (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 : Int) = (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161 : Int) * 62466148607773141389156379219429188650056830781049530980463846652165995801 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP3 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161) (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161 : Int) * 247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 = (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161 : Int) * 247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP3 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 3 q11EdgeS005G018082F04LogP3 q11EdgeS005G018082F04LogP4 q11EdgeS005G018082F04LogP3_exact hBridge19
theorem q11EdgeS005G018082F04LogP5_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F04LogP5 := by
  have hBridge1 : q11EdgeS005G018082F04LogP5 = N3.frac (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049) (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001) := by simp only [q11EdgeS005G018082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP4 = N3.frac (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161) (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401) := by simp only [q11EdgeS005G018082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3383170275409182900246272461458001778570596269321349395237899661322752237031419695612032161 : Int) * (42887523013695549201609 : Int) * (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 : Int) = (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049 : Int) * 247852311422356842436361238510214097311267856377565488510542501458483527497049332772223392683914401 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP4 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049) (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049 : Int) * 983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 = (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049 : Int) * 983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP4 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 4 q11EdgeS005G018082F04LogP4 q11EdgeS005G018082F04LogP5 q11EdgeS005G018082F04LogP4_exact hBridge19
theorem q11EdgeS005G018082F04LogP6_exact : (q11EdgeS005G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F04LogP6 := by
  have hBridge1 : q11EdgeS005G018082F04LogP6 = N3.frac (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841) (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601) := by simp only [q11EdgeS005G018082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082F04LogP5 = N3.frac (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049) (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001) := by simp only [q11EdgeS005G018082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge10 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge9.trans hBridge8
  have hInt11 : (983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145095793045862041009806251370301556711486774106820598320848592846880698682233334814956207118114367863197580947049 : Int) * (42887523013695549201609 : Int) * (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 : Int) = (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841 : Int) * 983424937290925905174674019077662394757410233989878099169980410681708131412599570615874596213403200877223070121012859793001 * 3967786024053269080038601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082F04LogP5 * (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841) (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841 : Int) * 3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 = (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841 : Int) * 3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082F04LogP5 * (q11EdgeS005G018082F04LogY ^ 2)) = q11EdgeS005G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04LogY ^ 2) 5 q11EdgeS005G018082F04LogP5 q11EdgeS005G018082F04LogP6 q11EdgeS005G018082F04LogP5_exact hBridge19
def q11EdgeS005G018082F04LogPositive : QI := ⟨((895291037343 : Rat) / 274877906944), ((3581164149375 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F04LogPositive_exact : logPos q11EdgeS005G018082F04LogArgument q11EdgeS005G018082F04LogK = q11EdgeS005G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082F04LogArgument q11EdgeS005G018082F04LogK q11EdgeS005G018082F04LogDown q11EdgeS005G018082F04LogUp q11EdgeS005G018082F04LogY q11EdgeS005G018082F04LogH0 q11EdgeS005G018082F04LogP6 q11EdgeS005G018082F04LogPositive
    q11EdgeS005G018082F04LogDown_exact q11EdgeS005G018082F04LogUp_exact q11EdgeS005G018082F04LogY_exact q11EdgeS005G018082F04LogH0_exact q11EdgeS005G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04LogDown = N3.frac (892418597923) (1099511627776) := by simp only [q11EdgeS005G018082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F04LogUp = N3.frac (223104649481) (274877906944) := by simp only [q11EdgeS005G018082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F04LogY = N3.frac (-207093029853) (1991930225699) := by simp only [q11EdgeS005G018082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082F04LogH0 = N3.frac (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452) (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385) := by simp only [q11EdgeS005G018082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F04LogP6 = N3.frac (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841) (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601) := by simp only [q11EdgeS005G018082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (892418597923 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1991930225699 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-207093029853 : Int) * 1 < (0 : Int) * 1991930225699 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G018082F04LogY) = N3.frac (207093029853) (1991930225699) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-207093029853) (1991930225699))
  have hInt18 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-207093029853 : Int) * (379991670805012714364592131320126081153473220440787404735020663766360628422302008559955151399533300427533057057868235934377452 : Int) * (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) = (-78693626425913846597951040177647766824040130315380035827616027875938797039023630149688653709124684515706721048429458932898477016006074556 : Int) * 1991930225699 * 378618600857006473492249497344900021981602940086103068180442458112457630593850834687111719542160232337730881996589951020305385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0) = N3.frac (-78693626425913846597951040177647766824040130315380035827616027875938797039023630149688653709124684515706721048429458932898477016006074556) (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-78693626425913846597951040177647766824040130315380035827616027875938797039023630149688653709124684515706721048429458932898477016006074556 : Int) * (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) = (-157387252851827693195902080355295533648080260630760071655232055751877594078047260299377307418249369031413442096858917865796954032012149112 : Int) * 1 * 754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) = N3.frac (-157387252851827693195902080355295533648080260630760071655232055751877594078047260299377307418249369031413442096858917865796954032012149112) (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7772551025303106576177814689354474469773717800140721938614452747474311273474982217597384982333401862693094596902665596114916785084916121731918521819501832714099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (207093029853 : Int) * (6222799163444814911241089401260600752494004035935645392037185184652725074773819899466667923788912734512137179961293126700177082054601841 : Int) * (7772551025303106576177814689354474469773717800140721938614452747474311273474982217597384982333401862693094596902665596114916785084916121731918521819501832714099 : Int) = (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 1991930225699 * 3902019721888398370268127352973447375670640312989348991797590601953838740867165132619661190507944971078513085024745256668124432257107371109949631601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) = N3.frac (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373) (7772551025303106576177814689354474469773717800140721938614452747474311273474982217597384982333401862693094596902665596114916785084916121731918521819501832714099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1991930225699 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-207093029853 : Int) * (-207093029853 : Int) * (3967786024053269080038601 : Int) = (42887523013695549201609 : Int) * 1991930225699 * 1991930225699 := by decide +kernel
  have hBridge37 : (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) = N3.frac (42887523013695549201609) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G018082F04LogY ^ 2) = (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogY) := pow_two q11EdgeS005G018082F04LogY
  have hBridge39 : (q11EdgeS005G018082F04LogY ^ 2) = N3.frac (42887523013695549201609) (3967786024053269080038601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3967786024053269080038601 - (42887523013695549201609 : Int) * 1) * (3967786024053269080038601 : Int) = (3924898501039573530836992 : Int) * 1 * 3967786024053269080038601 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2)) = N3.frac (3924898501039573530836992) (3967786024053269080038601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7772551025303106576177814689354474469773717800140721938614452747474311273474982217597384982333401862693094596902665596114916785084916121731918521819501832714099 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3967786024053269080038601 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7688538062166479875113370531680599741138782395578405771098499689606050813927190446312287203015250350981988688937660283454318000386270452484506770329858534801408 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3924898501039573530836992 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 3967786024053269080038601 * (7688538062166479875113370531680599741138782395578405771098499689606050813927190446312287203015250350981988688937660283454318000386270452484506770329858534801408 : Int) = (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 7772551025303106576177814689354474469773717800140721938614452747474311273474982217597384982333401862693094596902665596114916785084916121731918521819501832714099 * (3924898501039573530836992 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))) = N3.frac (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373) (7688538062166479875113370531680599741138782395578405771098499689606050813927190446312287203015250350981988688937660283454318000386270452484506770329858534801408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7688538062166479875113370531680599741138782395578405771098499689606050813927190446312287203015250350981988688937660283454318000386270452484506770329858534801408 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * (3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 : Int) = (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 1 * 7688538062166479875113370531680599741138782395578405771098499689606050813927190446312287203015250350981988688937660283454318000386270452484506770329858534801408 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2)))) = N3.frac (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373) (3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G018082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G018082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((223104649481 : Int) * 1099511627776 - (892418597923 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (892418597923 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (892418597923 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (892418597923 : Int) = (1 : Int) * 1099511627776 * (892418597923 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) / q11EdgeS005G018082F04LogDown) = N3.frac (1) (892418597923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-157387252851827693195902080355295533648080260630760071655232055751877594078047260299377307418249369031413442096858917865796954032012149112 : Int) * 3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 - (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115) * (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) = (-308864496400933577577658550104960097964358593331569224024139786667946794913037958947685836460915930958122150131348987655790560329722888931326642736714242112134157 : Int) * 754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 * 3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) = N3.frac (-308864496400933577577658550104960097964358593331569224024139786667946794913037958947685836460915930958122150131348987655790560329722888931326642736714242112134157) (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G018082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-308864496400933577577658550104960097964358593331569224024139786667946794913037958947685836460915930958122150131348987655790560329722888931326642736714242112134157 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) * (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Int) = (91945184059179171057942408843696579893981530709656696147549914022633392772289554212343134149992752484988268101883674479650110538632398953301192245658144073559683949769557767143 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogK : Rat) * L2.lo)) = N3.frac (91945184059179171057942408843696579893981530709656696147549914022633392772289554212343134149992752484988268101883674479650110538632398953301192245658144073559683949769557767143) (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-157387252851827693195902080355295533648080260630760071655232055751877594078047260299377307418249369031413442096858917865796954032012149112 : Int) * 3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 + (1288698332924500480731710472655503487468955042017523095959978679931376111347936341663096119119654833798733888400555310872203483834320089634241759373 : Int) * 754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115) * (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) = (-308864496399941279861306684734796680900413855646218128641786293884057611329490799341947925477835346946400015909323962561722132740351292248774216267695875957416947 : Int) * 754181835058936499568920601973446002032404405671513259094045130845630081632384060539837985554043220546518554168989756884232260874955089115 * 3844269031083239937556685265840299870569391197789202885549249844803025406963595223156143601507625175490994344468830141727159000193135226242253385164929267400704 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) = N3.frac (-308864496399941279861306684734796680900413855646218128641786293884057611329490799341947925477835346946400015909323962561722132740351292248774216267695875957416947) (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (892418597923 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-308864496399941279861306684734796680900413855646218128641786293884057611329490799341947925477835346946400015909323962561722132740351292248774216267695875957416947 : Int) * 892418597923 + (1 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) * (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) = (-308864496398282816467097200703723794073663604822972751897028295104338290535721828065083976762555839360816330240041242594073868823204786818488867171648418378900467 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 * 892418597923 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) / q11EdgeS005G018082F04LogDown)) = N3.frac (-308864496398282816467097200703723794073663604822972751897028295104338290535721828065083976762555839360816330240041242594073868823204786818488867171648418378900467) (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G018082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-308864496398282816467097200703723794073663604822972751897028295104338290535721828065083976762555839360816330240041242594073868823204786818488867171648418378900467 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040) * (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Int) = (91945184059229730313884974137696662687608155916515122229740572012504469736324558577002399355505085637795148982701277085937816067265909545488359539978014241172713959352887708697 : Int) * 1480043576967047375959323827348515450169215611148843110936461190249164781680984160915115286580435692564032822620499604564956215074357062103267553288497767949271040 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) / q11EdgeS005G018082F04LogDown)) + ((q11EdgeS005G018082F04LogK : Rat) * L2.hi)) = N3.frac (91945184059229730313884974137696662687608155916515122229740572012504469736324558577002399355505085637795148982701277085937816067265909545488359539978014241172713959352887708697) (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3581164149372 : Int) * 28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 ≤ (91945184059179171057942408843696579893981530709656696147549914022633392772289554212343134149992752484988268101883674479650110538632398953301192245658144073559683949769557767143 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (91945184059179171057942408843696579893981530709656696147549914022633392772289554212343134149992752484988268101883674479650110538632398953301192245658144073559683949769557767143 : Int) * 1099511627776 < ((3581164149372 : Int)+1) * 28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogK : Rat) * L2.lo))) = N3.frac (3581164149372) 1099511627776 := root129_rdn_cert (3581164149372 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3581164149375 : Int)-1) * 28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 < (91945184059229730313884974137696662687608155916515122229740572012504469736324558577002399355505085637795148982701277085937816067265909545488359539978014241172713959352887708697 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (91945184059229730313884974137696662687608155916515122229740572012504469736324558577002399355505085637795148982701277085937816067265909545488359539978014241172713959352887708697 : Int) * 1099511627776 ≤ (3581164149375 : Int) * 28229590930310199279009319827051457408317863677002775400857185177787109025592501848509126407250131465225845768365852443026661206709996454301215234537082060800000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) / q11EdgeS005G018082F04LogDown)) + ((q11EdgeS005G018082F04LogK : Rat) * L2.hi))) = N3.frac (3581164149375) 1099511627776 := root129_rup_cert (3581164149375 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G018082F04LogPositive.lo = N3.frac (895291037343) (274877906944) := by simp only [q11EdgeS005G018082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G018082F04LogPositive.hi = N3.frac (3581164149375) (1099511627776) := by simp only [q11EdgeS005G018082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3581164149372 : Int) * 274877906944 = (895291037343 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogK : Rat) * L2.lo))) = q11EdgeS005G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3581164149375 : Int) * 1099511627776 = (3581164149375 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G018082F04LogY * q11EdgeS005G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G018082F04LogY) * q11EdgeS005G018082F04LogP6) / ((1 : Rat) - (q11EdgeS005G018082F04LogY ^ 2))))) + ((q11EdgeS005G018082F04LogUp - q11EdgeS005G018082F04LogDown) / q11EdgeS005G018082F04LogDown)) + ((q11EdgeS005G018082F04LogK : Rat) * L2.hi))) = q11EdgeS005G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G018082F04LogValue : QI := ⟨((895291037343 : Rat) / 274877906944), ((3581164149375 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082F04LogValue_exact : logI q11EdgeS005G018082F04LogArgument = q11EdgeS005G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082F04LogArgument q11EdgeS005G018082F04LogK q11EdgeS005G018082F04LogPositive q11EdgeS005G018082F04LogValue q11EdgeS005G018082F04LogK_exact q11EdgeS005G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04LogArgument = N3.frac (10100164490808617274006261378348247296265715881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (10100164490808617274006261378348247296265715881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F04LogPositive.lo = N3.frac (895291037343) (274877906944) := by simp only [q11EdgeS005G018082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082F04LogPositive.hi = N3.frac (3581164149375) (1099511627776) := by simp only [q11EdgeS005G018082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082F04LogValue.lo = N3.frac (895291037343) (274877906944) := by simp only [q11EdgeS005G018082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082F04LogValue.hi = N3.frac (3581164149375) (1099511627776) := by simp only [q11EdgeS005G018082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (895291037343 : Int) * 274877906944 = (895291037343 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082F04LogPositive.lo = q11EdgeS005G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3581164149375 : Int) * 1099511627776 = (3581164149375 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082F04LogPositive.hi = q11EdgeS005G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082F04AtanMagnitude : Rat := ((98560647291377524228109 : Rat) / 19645948597950000000000)
def q11EdgeS005G018082F04AtanReduced : Rat := ((19645948597950000000000 : Rat) / 98560647291377524228109)
def q11EdgeS005G018082F04AtanRatio : Rat := ((-19976852899577524228109 : Rat) / 413888537763460096912436)
def q11EdgeS005G018082F04AtanDown : Rat := ((-1658416159 : Rat) / 34359738368)
def q11EdgeS005G018082F04AtanUp : Rat := ((-53069317087 : Rat) / 1099511627776)
def q11EdgeS005G018082F04AtanIndex : Nat := 1
theorem q11EdgeS005G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082F04AtanArgument = q11EdgeS005G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082F04AtanArgument = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 19645948597950000000000 ≤ (98560647291377524228109 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082F04AtanMagnitude = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (98560647291377524228109 : Int) * 19645948597950000000000 = (98560647291377524228109 : Int) * 19645948597950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F04AtanArgument = q11EdgeS005G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082F04AtanMagnitude = q11EdgeS005G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G018082F04AtanMagnitude = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 19645948597950000000000 < (98560647291377524228109 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (19645948597950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 19645948597950000000000 * (98560647291377524228109 : Int) = (19645948597950000000000 : Int) * 1 * (98560647291377524228109 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G018082F04AtanMagnitude) = N3.frac (19645948597950000000000) (98560647291377524228109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G018082F04AtanReduced = N3.frac (19645948597950000000000) (98560647291377524228109) := by simp only [q11EdgeS005G018082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19645948597950000000000 : Int) * 98560647291377524228109 = (19645948597950000000000 : Int) * 98560647291377524228109 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G018082F04AtanMagnitude) = q11EdgeS005G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G018082F04AtanIndex_exact : atIdx q11EdgeS005G018082F04AtanReduced = q11EdgeS005G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G018082F04AtanReduced = N3.frac (19645948597950000000000) (98560647291377524228109) := by simp only [q11EdgeS005G018082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (98560647291377524228109 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 98560647291377524228109 ≤ (19645948597950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (98560647291377524228109 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (19645948597950000000000 : Int) * 8 < (3 : Int) * 98560647291377524228109 := by decide +kernel
  have hBridge25 : q11EdgeS005G018082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G018082F04AtanIndex]
theorem q11EdgeS005G018082F04AtanRatio_exact : (q11EdgeS005G018082F04AtanReduced - (q11EdgeS005G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082F04AtanReduced * ((q11EdgeS005G018082F04AtanIndex : Rat) / 4)) = q11EdgeS005G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G018082F04AtanReduced = N3.frac (19645948597950000000000) (98560647291377524228109) := by simp only [q11EdgeS005G018082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G018082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G018082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G018082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (394242589165510096912436 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19645948597950000000000 : Int) * 4 - (1 : Int) * 98560647291377524228109) * (394242589165510096912436 : Int) = (-19976852899577524228109 : Int) * 98560647291377524228109 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082F04AtanReduced - ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19976852899577524228109) (394242589165510096912436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19645948597950000000000 : Int) * (1 : Int) * (98560647291377524228109 : Int) = (4911487149487500000000 : Int) * 98560647291377524228109 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082F04AtanReduced * ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4911487149487500000000) (98560647291377524228109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 98560647291377524228109 + (4911487149487500000000 : Int) * 1) * (98560647291377524228109 : Int) = (103472134440865024228109 : Int) * 1 * 98560647291377524228109 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082F04AtanReduced * ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (103472134440865024228109) (98560647291377524228109) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (394242589165510096912436 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (98560647291377524228109 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (413888537763460096912436 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (103472134440865024228109 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-19976852899577524228109 : Int) * 98560647291377524228109 * (413888537763460096912436 : Int) = (-19976852899577524228109 : Int) * 394242589165510096912436 * (103472134440865024228109 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082F04AtanReduced - ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F04AtanReduced * ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19976852899577524228109) (413888537763460096912436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082F04AtanRatio = N3.frac (-19976852899577524228109) (413888537763460096912436) := by simp only [q11EdgeS005G018082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (413888537763460096912436 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (413888537763460096912436 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-19976852899577524228109 : Int) * 413888537763460096912436 = (-19976852899577524228109 : Int) * 413888537763460096912436 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082F04AtanReduced - ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082F04AtanReduced * ((q11EdgeS005G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082F04AtanDown_exact : rdn q11EdgeS005G018082F04AtanRatio = q11EdgeS005G018082F04AtanDown := by
  have hBridge1 : q11EdgeS005G018082F04AtanRatio = N3.frac (-19976852899577524228109) (413888537763460096912436) := by simp only [q11EdgeS005G018082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (413888537763460096912436 : Nat) := by decide +kernel
  have hInt3 : (-53069317088 : Int) * 413888537763460096912436 ≤ (-19976852899577524228109 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-19976852899577524228109 : Int) * 1099511627776 < ((-53069317088 : Int)+1) * 413888537763460096912436 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082F04AtanRatio) = N3.frac (-53069317088) 1099511627776 := root129_rdn_cert (-53069317088 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53069317088 : Int) * 34359738368 = (-1658416159 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082F04AtanRatio) = q11EdgeS005G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082F04AtanUp_exact : rup q11EdgeS005G018082F04AtanRatio = q11EdgeS005G018082F04AtanUp := by
  have hBridge1 : q11EdgeS005G018082F04AtanRatio = N3.frac (-19976852899577524228109) (413888537763460096912436) := by simp only [q11EdgeS005G018082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (413888537763460096912436 : Nat) := by decide +kernel
  have hInt3 : ((-53069317087 : Int)-1) * 413888537763460096912436 < (-19976852899577524228109 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-19976852899577524228109 : Int) * 1099511627776 ≤ (-53069317087 : Int) * 413888537763460096912436 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082F04AtanRatio) = N3.frac (-53069317087) 1099511627776 := root129_rup_cert (-53069317087 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082F04AtanUp = N3.frac (-53069317087) (1099511627776) := by simp only [q11EdgeS005G018082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-53069317087 : Int) * 1099511627776 = (-53069317087 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082F04AtanRatio) = q11EdgeS005G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082F04AtanH0 : Rat := ((7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS005G018082F04AtanH1 : Rat := ((2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS005G018082F04AtanH2 : Rat := ((1138440546865620713192555985325830414595361616724257535826616741637 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G018082F04AtanH3 : Rat := ((137736315911247568801745150038867131214297279 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G018082F04AtanH4 : Rat := ((12961754730483633518135 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082F04AtanP1 : Rat := ((2750344156432313281 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G018082F04AtanP2 : Rat := ((7564392978821372948105966444928984961 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G018082F04AtanP3 : Rat := ((20804684026258982403167367332662862711981393216489567041 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G018082F04AtanP4 : Rat := ((57220041138042084006618515471729161741844036659579357658556310425764171521 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G018082F04AtanP5 : Rat := ((157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G018082F04AtanP6 : Rat := ((432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G018082F04AtanH6_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 6 0 = q11EdgeS005G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082F04AtanH5_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 5 1 = q11EdgeS005G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2750344156432313281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH6)) = q11EdgeS005G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 5 0 q11EdgeS005G018082F04AtanH6 q11EdgeS005G018082F04AtanH5 q11EdgeS005G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b4b0333584435640 : q11EdgeS005G018082F04AtanH4 = N3.frac (12961754730483633518135) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanH4_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 4 2 = q11EdgeS005G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH4 = N3.frac (12961754730483633518135) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b4b0333584435640
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2750344156432313281 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2750344156432313281 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH5) = N3.frac (-2750344156432313281) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2750344156432313281 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12961754730483633518135 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH5)) = N3.frac (12961754730483633518135) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12961754730483633518135 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12961754730483633518135 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH5)) = q11EdgeS005G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 4 1 q11EdgeS005G018082F04AtanH5 q11EdgeS005G018082F04AtanH4 q11EdgeS005G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7853cf9c7613e21c : q11EdgeS005G018082F04AtanH3 = N3.frac (137736315911247568801745150038867131214297279) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanH3_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 3 3 = q11EdgeS005G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH3 = N3.frac (137736315911247568801745150038867131214297279) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7853cf9c7613e21c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH4 = N3.frac (12961754730483633518135) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_b4b0333584435640
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2750344156432313281 : Int) * (12961754730483633518135 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-35649286380094555215300967592086514850935 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH4) = N3.frac (-35649286380094555215300967592086514850935) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-35649286380094555215300967592086514850935 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137736315911247568801745150038867131214297279 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH4)) = N3.frac (137736315911247568801745150038867131214297279) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137736315911247568801745150038867131214297279 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137736315911247568801745150038867131214297279 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH4)) = q11EdgeS005G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 3 2 q11EdgeS005G018082F04AtanH4 q11EdgeS005G018082F04AtanH3 q11EdgeS005G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acde5987208c9598 : q11EdgeS005G018082F04AtanH2 = N3.frac (1138440546865620713192555985325830414595361616724257535826616741637) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanH2_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 2 4 = q11EdgeS005G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH2 = N3.frac (1138440546865620713192555985325830414595361616724257535826616741637) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_acde5987208c9598
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH3 = N3.frac (137736315911247568801745150038867131214297279) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_7853cf9c7613e21c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2750344156432313281 : Int) * (137736315911247568801745150038867131214297279 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-378822271595014804167531637282697071534867631962661894793862399 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH3) = N3.frac (-378822271595014804167531637282697071534867631962661894793862399) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-378822271595014804167531637282697071534867631962661894793862399 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138440546865620713192555985325830414595361616724257535826616741637 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH3)) = N3.frac (1138440546865620713192555985325830414595361616724257535826616741637) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138440546865620713192555985325830414595361616724257535826616741637 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138440546865620713192555985325830414595361616724257535826616741637 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH3)) = q11EdgeS005G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 2 3 q11EdgeS005G018082F04AtanH3 q11EdgeS005G018082F04AtanH2 q11EdgeS005G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ea517802f1c6e36 : q11EdgeS005G018082F04AtanH1 = N3.frac (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanH1_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 1 5 = q11EdgeS005G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH1 = N3.frac (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_3ea517802f1c6e36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH2 = N3.frac (1138440546865620713192555985325830414595361616724257535826616741637) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_acde5987208c9598
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2750344156432313281 : Int) * (1138440546865620713192555985325830414595361616724257535826616741637 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-3131103305517467013880609213565553299421807527847584645007224232215264554078620780997 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH2) = N3.frac (-3131103305517467013880609213565553299421807527847584645007224232215264554078620780997) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-3131103305517467013880609213565553299421807527847584645007224232215264554078620780997 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH2)) = N3.frac (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH2)) = q11EdgeS005G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 1 4 q11EdgeS005G018082F04AtanH2 q11EdgeS005G018082F04AtanH1 q11EdgeS005G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2c59951d359a637 : q11EdgeS005G018082F04AtanH0 = N3.frac (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanH0_exact : hsum (-q11EdgeS005G018082F04AtanDown ^ 2) 0 6 = q11EdgeS005G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge8 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (-2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082F04AtanH0 = N3.frac (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f2c59951d359a637
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082F04AtanH1 = N3.frac (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_3ea517802f1c6e36
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2750344156432313281 : Int) * (2240651467215199609898097893167598783872558091577373562400836109016219184857937194612283 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-6162562669456813228825980172414384419631069309087897673610953752070701039721186651438007582362919586630523 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH1) = N3.frac (-6162562669456813228825980172414384419631069309087897673610953752070701039721186651438007582362919586630523) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-6162562669456813228825980172414384419631069309087897673610953752070701039721186651438007582362919586630523 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH1)) = N3.frac (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082F04AtanDown ^ 2)) * q11EdgeS005G018082F04AtanH1)) = q11EdgeS005G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082F04AtanDown ^ 2) 0 5 q11EdgeS005G018082F04AtanH1 q11EdgeS005G018082F04AtanH0 q11EdgeS005G018082F04AtanH1_exact hBridge33
theorem q11EdgeS005G018082F04AtanP0_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ee575b1dc181a6c : q11EdgeS005G018082F04AtanP1 = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP1_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP1 = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8ee575b1dc181a6c
  have hBridge2 : q11EdgeS005G018082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP0 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2750344156432313281 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2750344156432313281 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP0 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 0 q11EdgeS005G018082F04AtanP0 q11EdgeS005G018082F04AtanP1 q11EdgeS005G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_27c91b14895c3c0e : q11EdgeS005G018082F04AtanP2 = N3.frac (7564392978821372948105966444928984961) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP2_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP2 = N3.frac (7564392978821372948105966444928984961) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_27c91b14895c3c0e
  have hBridge2 : q11EdgeS005G018082F04AtanP1 = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8ee575b1dc181a6c
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2750344156432313281 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (7564392978821372948105966444928984961 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP1 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (7564392978821372948105966444928984961) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7564392978821372948105966444928984961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (7564392978821372948105966444928984961 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP1 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 1 q11EdgeS005G018082F04AtanP1 q11EdgeS005G018082F04AtanP2 q11EdgeS005G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fdf9cf05dd1f0172 : q11EdgeS005G018082F04AtanP3 = N3.frac (20804684026258982403167367332662862711981393216489567041) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP3_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP3 = N3.frac (20804684026258982403167367332662862711981393216489567041) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fdf9cf05dd1f0172
  have hBridge2 : q11EdgeS005G018082F04AtanP2 = N3.frac (7564392978821372948105966444928984961) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_27c91b14895c3c0e
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7564392978821372948105966444928984961 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (20804684026258982403167367332662862711981393216489567041 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP2 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (20804684026258982403167367332662862711981393216489567041) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20804684026258982403167367332662862711981393216489567041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (20804684026258982403167367332662862711981393216489567041 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP2 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 2 q11EdgeS005G018082F04AtanP2 q11EdgeS005G018082F04AtanP3 q11EdgeS005G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6886d397a9fca7f : q11EdgeS005G018082F04AtanP4 = N3.frac (57220041138042084006618515471729161741844036659579357658556310425764171521) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP4_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP4 = N3.frac (57220041138042084006618515471729161741844036659579357658556310425764171521) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a6886d397a9fca7f
  have hBridge2 : q11EdgeS005G018082F04AtanP3 = N3.frac (20804684026258982403167367332662862711981393216489567041) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_fdf9cf05dd1f0172
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20804684026258982403167367332662862711981393216489567041 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (57220041138042084006618515471729161741844036659579357658556310425764171521 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP3 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (57220041138042084006618515471729161741844036659579357658556310425764171521) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57220041138042084006618515471729161741844036659579357658556310425764171521 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (57220041138042084006618515471729161741844036659579357658556310425764171521 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP3 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 3 q11EdgeS005G018082F04AtanP3 q11EdgeS005G018082F04AtanP4 q11EdgeS005G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a0bd4095f0441b0 : q11EdgeS005G018082F04AtanP5 = N3.frac (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP5_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP5 = N3.frac (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3a0bd4095f0441b0
  have hBridge2 : q11EdgeS005G018082F04AtanP4 = N3.frac (57220041138042084006618515471729161741844036659579357658556310425764171521) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a6886d397a9fca7f
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57220041138042084006618515471729161741844036659579357658556310425764171521 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP4 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP4 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 4 q11EdgeS005G018082F04AtanP4 q11EdgeS005G018082F04AtanP5 q11EdgeS005G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b76f0e08976b7989 : q11EdgeS005G018082F04AtanP6 = N3.frac (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanP6_exact : (q11EdgeS005G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G018082F04AtanP6 = N3.frac (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_b76f0e08976b7989
  have hBridge2 : q11EdgeS005G018082F04AtanP5 = N3.frac (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3a0bd4095f0441b0
  have hBridge3 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1658416159 : Int) * (-1658416159 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2750344156432313281 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082F04AtanDown ^ 2) = (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanDown) := pow_two q11EdgeS005G018082F04AtanDown
  have hBridge10 : (q11EdgeS005G018082F04AtanDown ^ 2) = N3.frac (2750344156432313281) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157374805774830618753006246602044759350392023546120118233031223965665317260380597198490270401 : Int) * (2750344156432313281 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082F04AtanP5 * (q11EdgeS005G018082F04AtanDown ^ 2)) = N3.frac (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082F04AtanP5 * (q11EdgeS005G018082F04AtanDown ^ 2)) = q11EdgeS005G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082F04AtanDown ^ 2) 5 q11EdgeS005G018082F04AtanP5 q11EdgeS005G018082F04AtanP6 q11EdgeS005G018082F04AtanP5_exact hBridge19
def q11EdgeS005G018082F04AtanSeries : QI := ⟨((-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631 : Rat) / (45045 * 2 ^ 455)), ((-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS005G018082F04AtanShifted : QI := ⟨((78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457 : Rat) / (4295825958251953125 * 2 ^ 455)), ((78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G018082F04AtanPositive : QI := ⟨((549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Rat) / (4295825958251953125 * 2 ^ 455)), ((549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G018082F04AtanValue : QI := ⟨((755390050723 : Rat) / 549755813888), ((188847512681 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_d9975a8c6224fa44 : q11EdgeS005G018082F04AtanSeries.lo = N3.frac (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d507142f2c787398 : q11EdgeS005G018082F04AtanSeries.hi = N3.frac (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanSeries_exact : atser q11EdgeS005G018082F04AtanRatio = q11EdgeS005G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082F04AtanRatio q11EdgeS005G018082F04AtanDown q11EdgeS005G018082F04AtanUp q11EdgeS005G018082F04AtanH0 q11EdgeS005G018082F04AtanP6 q11EdgeS005G018082F04AtanSeries
    q11EdgeS005G018082F04AtanDown_exact q11EdgeS005G018082F04AtanUp_exact q11EdgeS005G018082F04AtanH0_exact q11EdgeS005G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04AtanDown = N3.frac (-1658416159) (34359738368) := by simp only [q11EdgeS005G018082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082F04AtanUp = N3.frac (-53069317087) (1099511627776) := by simp only [q11EdgeS005G018082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082F04AtanH0 = N3.frac (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f2c59951d359a637
  have hBridge7 : q11EdgeS005G018082F04AtanP6 = N3.frac (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_b76f0e08976b7989
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1658416159 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1658416159 : Int) * (7940810141736140974502668422049316865440466618159006196077134374723617064606878673311176278944222584325141637 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-13169167854606296506417232299745618984557698492054978706955442057456007698872194574371736776298590193537555000764512283 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) = N3.frac (-13169167854606296506417232299745618984557698492054978706955442057456007698872194574371736776298590193537555000764512283) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G018082F04AtanDown) = N3.frac (1658416159) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1658416159) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1658416159 : Int) * (432834877432475662808449509785800920611802129492709267991698916132924400987016310493398754503868863599633495681 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) = N3.frac (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat)) = N3.frac (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-13169167854606296506417232299745618984557698492054978706955442057456007698872194574371736776298590193537555000764512283 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) - (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat))) = N3.frac (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-13169167854606296506417232299745618984557698492054978706955442057456007698872194574371736776298590193537555000764512283 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (717820354912802070575767988764400875499688817661319522726494960377627618522263398518813757299690151410599095715027109279 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-202116319872600662606574542711230556877382654663526475565952545258624537130652011193420551515716208361953431128537646503036678282030009789161 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) + (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat))) = N3.frac (-202116319872600662606574542711230556877382654663526475565952545258624537130652011193420551515716208361953431128537646503036678282030009789161) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-53069317087 : Int) * 34359738368 - (-1658416159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G018082F04AtanUp - q11EdgeS005G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-202116319872600662606574542711230556877382654663526475565952545258624537130652011193420551515716208361953431128537646503036678282030009789161 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) + (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F04AtanUp - q11EdgeS005G018082F04AtanDown)) = N3.frac (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G018082F04AtanSeries.lo = N3.frac (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9975a8c6224fa44
  have hBridge53 : q11EdgeS005G018082F04AtanSeries.hi = N3.frac (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d507142f2c787398
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) - (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat))) = q11EdgeS005G018082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G018082F04AtanDown * q11EdgeS005G018082F04AtanH0) + (((-q11EdgeS005G018082F04AtanDown) * q11EdgeS005G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G018082F04AtanUp - q11EdgeS005G018082F04AtanDown)) = q11EdgeS005G018082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_802d922e615afd49 : q11EdgeS005G018082F04AtanShifted.lo = N3.frac (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35421f15632d3688 : q11EdgeS005G018082F04AtanShifted.hi = N3.frac (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanShifted_exact : atanS q11EdgeS005G018082F04AtanReduced = q11EdgeS005G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082F04AtanReduced q11EdgeS005G018082F04AtanRatio q11EdgeS005G018082F04AtanIndex q11EdgeS005G018082F04AtanSeries q11EdgeS005G018082F04AtanShifted
    q11EdgeS005G018082F04AtanIndex_exact q11EdgeS005G018082F04AtanRatio_exact q11EdgeS005G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082F04AtanSeries.lo = N3.frac (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d9975a8c6224fa44
  have hBridge9 : q11EdgeS005G018082F04AtanSeries.hi = N3.frac (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d507142f2c787398
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-202116319872600667581069602256948905967454816800824542778796051651568829625262086610379947875001560097332769215390395778488411587167877092631 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G018082F04AtanSeries.lo) = N3.frac (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-202116319868789172543962478949337561670939624712925452981104411175721880492810653258541877010411165419968538327774798996391279603653662714601 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G018082F04AtanSeries.hi) = N3.frac (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082F04AtanShifted.lo = N3.frac (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_802d922e615afd49
  have hBridge21 : q11EdgeS005G018082F04AtanShifted.hi = N3.frac (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_35421f15632d3688
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G018082F04AtanSeries.lo) = q11EdgeS005G018082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G018082F04AtanSeries.hi) = q11EdgeS005G018082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7c41253c806e71aa : q11EdgeS005G018082F04AtanPositive.lo = N3.frac (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9963af7c3e29b8d : q11EdgeS005G018082F04AtanPositive.hi = N3.frac (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082F04AtanPositive_exact : atanP q11EdgeS005G018082F04AtanMagnitude = q11EdgeS005G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082F04AtanMagnitude q11EdgeS005G018082F04AtanReduced q11EdgeS005G018082F04AtanShifted q11EdgeS005G018082F04AtanPositive
    q11EdgeS005G018082F04AtanReduced_exact q11EdgeS005G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04AtanMagnitude = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 19645948597950000000000 < (98560647291377524228109 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G018082F04AtanShifted.lo = N3.frac (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_802d922e615afd49
  have hBridge24 : q11EdgeS005G018082F04AtanShifted.hi = N3.frac (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_35421f15632d3688
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (78633764703177272439363905155330901994352831529655978421743666246447530717914205727732281607291509156519582411796646036324802268655047008345960138077340519 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F04AtanShifted.hi) = N3.frac (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (78633764702813779946164682724758332999161016099488229794492866790858239041302434791386838222333642001620112128980486252615049592962745741275751309211106457 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F04AtanShifted.lo) = N3.frac (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G018082F04AtanPositive.lo = N3.frac (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c41253c806e71aa
  have hBridge46 : q11EdgeS005G018082F04AtanPositive.hi = N3.frac (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c9963af7c3e29b8d
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G018082F04AtanShifted.hi) = q11EdgeS005G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G018082F04AtanShifted.lo) = q11EdgeS005G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G018082F04AtanValue_exact : atanI q11EdgeS005G018082F04AtanArgument = q11EdgeS005G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082F04AtanArgument q11EdgeS005G018082F04AtanMagnitude q11EdgeS005G018082F04AtanPositive q11EdgeS005G018082F04AtanValue
    q11EdgeS005G018082F04AtanMagnitude_exact q11EdgeS005G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04AtanArgument = N3.frac (98560647291377524228109) (19645948597950000000000) := by simp only [q11EdgeS005G018082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19645948597950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 19645948597950000000000 ≤ (98560647291377524228109 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082F04AtanPositive.lo = N3.frac (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_7c41253c806e71aa
  have hBridge10 : q11EdgeS005G018082F04AtanPositive.hi = N3.frac (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c9963af7c3e29b8d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1510780101446 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282055978646295209159214614380891659695472607412093226089707334551212041998574994270722211769074674884340375977227537019943503234707330287144883527285211136 rfl
  have hInt13 : (549156507821670959221111078385861681480456121916716134139128043394439411355073306082212494162969608143949835364161290855880951469183750693413119648800734361 : Int) * 1099511627776 < ((1510780101446 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 117607721743055527959856319778228997652669178380878478321666274116901931793759105536751859024400420460929982735593019437772147770675325712855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS005G018082F04AtanPositive.lo) = N3.frac (1510780101446) 1099511627776 := root129_rdn_cert (1510780101446 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1510780101448 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 282056503335952565426853133547068441074144150293050055021019586837647100803293124660229398985019402783639252422400297194725216852162509947503588781512982527 rfl
  have hInt17 : (549156507822034451716308619318381004161243292017679486053119551778993561553741945061898507416889145797886676000944826116317055938440154742771906732693881703 : Int) * 1099511627776 ≤ (1510780101448 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 117607197053398171692217800612052216273997635499921649390354021830466872989040975147244671808455692561631106290420259262990434153220146052496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS005G018082F04AtanPositive.hi) = N3.frac (1510780101448) 1099511627776 := root129_rup_cert (1510780101448 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G018082F04AtanValue.lo = N3.frac (755390050723) (549755813888) := by simp only [q11EdgeS005G018082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G018082F04AtanValue.hi = N3.frac (188847512681) (137438953472) := by simp only [q11EdgeS005G018082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1510780101446 : Int) * 549755813888 = (755390050723 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G018082F04AtanPositive.lo) = q11EdgeS005G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1510780101448 : Int) * 137438953472 = (188847512681 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G018082F04AtanPositive.hi) = q11EdgeS005G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G018082F04 : EV := ⟨⟨((4959103688955 : Rat) / 1099511627776), ((4959103688965 : Rat) / 1099511627776)⟩, ⟨((895291037343 : Rat) / 549755813888), ((3581164149375 : Rat) / 2199023255552)⟩, ⟨((755390050723 : Rat) / 549755813888), ((188847512681 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G018082F04AtU_exact : edge q11EdgeS005G018082F04U q11EdgeS005G018082Y = q11EdgeS005G018082F04 := by
  refine q11Edge082_exact q11EdgeS005G018082F04U q11EdgeS005G018082Y q11EdgeS005G018082F04LogArgument q11EdgeS005G018082F04AtanArgument q11EdgeS005G018082F04LogValue q11EdgeS005G018082F04AtanValue q11EdgeS005G018082F04
    q11EdgeS005G018082F04LogArgument_exact q11EdgeS005G018082F04AtanArgument_exact q11EdgeS005G018082F04LogValue_exact q11EdgeS005G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082F04U = N3.frac (98560647291377524228109) (19719906039674818205000) := by simp only [q11EdgeS005G018082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 19719906039674818205000 ≤ (98560647291377524228109 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082F04LogValue.lo = N3.frac (895291037343) (274877906944) := by simp only [q11EdgeS005G018082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082F04LogValue.hi = N3.frac (3581164149375) (1099511627776) := by simp only [q11EdgeS005G018082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (895291037343 : Int) * (549755813888 : Int) = (895291037343 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) = N3.frac (895291037343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3581164149375 : Int) * (2199023255552 : Int) = (3581164149375 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) = N3.frac (3581164149375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082F04AtanValue.lo = N3.frac (755390050723) (549755813888) := by simp only [q11EdgeS005G018082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082F04AtanValue.hi = N3.frac (188847512681) (137438953472) := by simp only [q11EdgeS005G018082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((895291037343 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (345535223455 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (345535223455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2168226598927263300229642846208000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (98560647291377524228109 : Int) * (345535223455 : Int) * (2168226598927263300229642846208000 : Int) = (6811235057139114665784863941419319 : Int) * 19719906039674818205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (6811235057139114665784863941419319) (2168226598927263300229642846208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (755390050723 : Int) * (16939270304119244533044084736 : Int) = (23188053293604533177840390625 : Int) * 3943981207934963641 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.lo) = N3.frac (23188053293604533177840390625) (16939270304119244533044084736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2168226598927263300229642846208000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16939270304119244533044084736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2168226598927263300229642846208000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6811235057139114665784863941419319 : Int) * 16939270304119244533044084736 + (23188053293604533177840390625 : Int) * 2168226598927263300229642846208000) * (2168226598927263300229642846208000 : Int) = (9779305878720494912548433941419319 : Int) * 2168226598927263300229642846208000 * 16939270304119244533044084736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.lo)) = N3.frac (9779305878720494912548433941419319) (2168226598927263300229642846208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3581164149375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1382140893823 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (1382140893823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (98560647291377524228109 : Int) * (1382140893823 : Int) * (43364531978545266004592856924160000 : Int) = (136224701143077975257571411401070707 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (136224701143077975257571411401070707) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (188847512681 : Int) * (4234817576029811133261021184 : Int) = (5797013323408807493131171875 : Int) * 3943981207934963641 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.hi) = N3.frac (5797013323408807493131171875) (4234817576029811133261021184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4234817576029811133261021184 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((136224701143077975257571411401070707 : Int) * 4234817576029811133261021184 + (5797013323408807493131171875 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (195586117574784163987234611401070707 : Int) * 43364531978545266004592856924160000 * 4234817576029811133261021184 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.hi)) = N3.frac (195586117574784163987234611401070707) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2168226598927263300229642846208000 : Nat) := by decide +kernel
  have hInt79 : (4959103688955 : Int) * 2168226598927263300229642846208000 ≤ (9779305878720494912548433941419319 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9779305878720494912548433941419319 : Int) * 1099511627776 < ((4959103688955 : Int)+1) * 2168226598927263300229642846208000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.lo))) = N3.frac (4959103688955) 1099511627776 := root129_rdn_cert (4959103688955 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt83 : ((4959103688965 : Int)-1) * 43364531978545266004592856924160000 < (195586117574784163987234611401070707 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (195586117574784163987234611401070707 : Int) * 1099511627776 ≤ (4959103688965 : Int) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.hi))) = N3.frac (4959103688965) 1099511627776 := root129_rup_cert (4959103688965 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082F04.g.lo = N3.frac (4959103688955) (1099511627776) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4959103688955 : Int) * 1099511627776 = (4959103688955 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.lo))) = q11EdgeS005G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082F04.g.hi = N3.frac (4959103688965) (1099511627776) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4959103688965 : Int) * 1099511627776 = (4959103688965 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082F04AtanValue.hi))) = q11EdgeS005G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082F04.l.lo = N3.frac (895291037343) (549755813888) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (895291037343 : Int) * 549755813888 = (895291037343 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.lo) = q11EdgeS005G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082F04.l.hi = N3.frac (3581164149375) (2199023255552) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3581164149375 : Int) * 2199023255552 = (3581164149375 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082F04LogValue.hi) = q11EdgeS005G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082F04.a.lo = N3.frac (755390050723) (549755813888) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (755390050723 : Int) * 549755813888 = (755390050723 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082F04AtanValue.lo = q11EdgeS005G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082F04.a.hi = N3.frac (188847512681) (137438953472) := by simp only [q11EdgeS005G018082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (188847512681 : Int) * 137438953472 = (188847512681 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082F04AtanValue.hi = q11EdgeS005G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082F04_exact : edge (q11EdgeS005G018082X + frequencyEdge 4) q11EdgeS005G018082Y = q11EdgeS005G018082F04 := by
  rw [q11EdgeS005G018082F04U_exact]
  exact q11EdgeS005G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
