/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082F00U : Rat := ((7989758739834304917861 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082F00LogArgument : Rat := ((145480321720347991255542893570525049956815321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082F00AtanArgument : Rat := ((7989758739834304917861 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082F00U_exact : q11EdgeS005G027082X + frequencyEdge 0 = q11EdgeS005G027082F00U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 2 + (1 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (7989758739834304917861 : Int) * 13704999256244439445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X + frequencyEdge 0) = N3.frac (7989758739834304917861) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082F00U = N3.frac (7989758739834304917861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7989758739834304917861 : Int) * 13704999256244439445000 = (7989758739834304917861 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X + frequencyEdge 0) = q11EdgeS005G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082F00LogArgument_exact : q11EdgeS005G027082F00U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082F00LogArgument := by
  have hBridge1 : q11EdgeS005G027082F00U = N3.frac (7989758739834304917861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7989758739834304917861 : Int) * (7989758739834304917861 : Int) * (187827004613660638359783856482271908025000000 : Int) = (63836244720758660138637268570525049956815321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00U * q11EdgeS005G027082F00U) = N3.frac (63836244720758660138637268570525049956815321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00U ^ 2) = (q11EdgeS005G027082F00U * q11EdgeS005G027082F00U) := pow_two q11EdgeS005G027082F00U
  have hBridge8 : (q11EdgeS005G027082F00U ^ 2) = N3.frac (63836244720758660138637268570525049956815321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((63836244720758660138637268570525049956815321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082F00U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082F00LogArgument = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 = (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082F00U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082F00AtanArgument_exact : q11EdgeS005G027082F00U / q11EdgeS005G027082Y = q11EdgeS005G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G027082F00U = N3.frac (7989758739834304917861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7989758739834304917861 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (7989758739834304917861 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00U / q11EdgeS005G027082Y) = N3.frac (7989758739834304917861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082F00AtanArgument = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7989758739834304917861 : Int) * 9035711206075000000000 = (7989758739834304917861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F00U / q11EdgeS005G027082Y) = q11EdgeS005G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082F00LogK : Int := 0
def q11EdgeS005G027082F00LogDown : Rat := ((851620381601 : Rat) / 1099511627776)
def q11EdgeS005G027082F00LogUp : Rat := ((425810190801 : Rat) / 549755813888)
def q11EdgeS005G027082F00LogY : Rat := ((-247891246175 : Rat) / 1951132009377)
theorem q11EdgeS005G027082F00LogK_exact : logRed q11EdgeS005G027082F00LogArgument = q11EdgeS005G027082F00LogK := by
  have hBridge1 : q11EdgeS005G027082F00LogArgument = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (88215425664902941766124636018907281470679081 : Int) * 145480321720347991255542893570525049956815321 + (-68326748503628833762691231010012802176470159 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082F00LogArgument.num = (145480321720347991255542893570525049956815321 : Int) ∧ q11EdgeS005G027082F00LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (88215425664902941766124636018907281470679081) (-68326748503628833762691231010012802176470159) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145480321720347991255542893570525049956815321 := by decide +kernel
  have hInt6 : (145480321720347991255542893570525049956815321 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 145480321720347991255542893570525049956815321 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93913502306830319179891928241135954012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (145480321720347991255542893570525049956815321 : Int) * 2 * (93913502306830319179891928241135954012500000 : Int) = (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082F00LogArgument / pow2z (-1 : Int)) = N3.frac (145480321720347991255542893570525049956815321) (93913502306830319179891928241135954012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (93913502306830319179891928241135954012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 93913502306830319179891928241135954012500000 < (145480321720347991255542893570525049956815321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145480321720347991255542893570525049956815321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G027082F00LogArgument (-1) he hBridge43
theorem q11EdgeS005G027082F00LogDown_exact : rdn (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK) = q11EdgeS005G027082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogArgument = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145480321720347991255542893570525049956815321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK) = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : (851620381601 : Int) * 187827004613660638359783856482271908025000000 ≤ (145480321720347991255542893570525049956815321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (145480321720347991255542893570525049956815321 : Int) * 1099511627776 < ((851620381601 : Int)+1) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK)) = N3.frac (851620381601) 1099511627776 := root129_rdn_cert (851620381601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F00LogDown = N3.frac (851620381601) (1099511627776) := by simp only [q11EdgeS005G027082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (851620381601 : Int) * 1099511627776 = (851620381601 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK)) = q11EdgeS005G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F00LogUp_exact : rup (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK) = q11EdgeS005G027082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G027082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogArgument = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (145480321720347991255542893570525049956815321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (145480321720347991255542893570525049956815321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK) = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (187827004613660638359783856482271908025000000 : Nat) := by decide +kernel
  have hInt17 : ((851620381602 : Int)-1) * 187827004613660638359783856482271908025000000 < (145480321720347991255542893570525049956815321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (145480321720347991255542893570525049956815321 : Int) * 1099511627776 ≤ (851620381602 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK)) = N3.frac (851620381602) 1099511627776 := root129_rup_cert (851620381602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082F00LogUp = N3.frac (425810190801) (549755813888) := by simp only [q11EdgeS005G027082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (851620381602 : Int) * 549755813888 = (425810190801 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082F00LogArgument / pow2z q11EdgeS005G027082F00LogK)) = q11EdgeS005G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082F00LogY_exact : logCoordinate q11EdgeS005G027082F00LogDown = q11EdgeS005G027082F00LogY := by
  have hBridge1 : q11EdgeS005G027082F00LogDown = N3.frac (851620381601) (1099511627776) := by simp only [q11EdgeS005G027082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((851620381601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-247891246175 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082F00LogDown - (1 : Rat)) = N3.frac (-247891246175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((851620381601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1951132009377 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082F00LogDown + (1 : Rat)) = N3.frac (1951132009377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-247891246175 : Int) * 1099511627776 * (1951132009377 : Int) = (-247891246175 : Int) * 1099511627776 * (1951132009377 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082F00LogDown - (1 : Rat)) / (q11EdgeS005G027082F00LogDown + (1 : Rat))) = N3.frac (-247891246175) (1951132009377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082F00LogDown = ((q11EdgeS005G027082F00LogDown - (1 : Rat)) / (q11EdgeS005G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082F00LogDown = N3.frac (-247891246175) (1951132009377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-247891246175 : Int) * 1951132009377 = (-247891246175 : Int) * 1951132009377 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082F00LogDown = q11EdgeS005G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082F00LogH0 : Rat := ((6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372 : Rat) / 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997)
def q11EdgeS005G027082F00LogH1 : Rat := ((604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031 : Rat) / 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093)
def q11EdgeS005G027082F00LogH2 : Rat := ((477540023878796580350079038659045998503270564714790864915208451866316144992 : Rat) / 2360142051613374871961174011909782589188405213281676245355423474508968990585)
def q11EdgeS005G027082F00LogH3 : Rat := ((17938510281217396981153054070350257757382815323839 : Rat) / 123992332819966121745135857582441508693504577214373)
def q11EdgeS005G027082F00LogH4 : Rat := ((523816394167192294375124 : Rat) / 4652897477574536197245491)
def q11EdgeS005G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F00LogP1 : Rat := ((61450069930194452130625 : Rat) / 3806916118015529615928129)
def q11EdgeS005G027082F00LogP2 : Rat := ((3776111094425788398949925300843604602062890625 : Rat) / 14492610329606429814366528808337319197942093440641)
def q11EdgeS005G027082F00LogP3 : Rat := ((232042290816647803158643443420237011277468084188967590602277587890625 : Rat) / 55172151855897074928962509369319592994014667323467756384931977326183690689)
def q11EdgeS005G027082F00LogP4 : Rat := ((14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625 : Rat) / 210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881)
def q11EdgeS005G027082F00LogP5 : Rat := ((876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625 : Rat) / 799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649)
def q11EdgeS005G027082F00LogP6 : Rat := ((53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625 : Rat) / 3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721)
theorem q11EdgeS005G027082F00LogH6_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 6 0 = q11EdgeS005G027082F00LogH6 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082F00LogH5_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 5 1 = q11EdgeS005G027082F00LogH5 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3806916118015529615928129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH6)) = q11EdgeS005G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 5 0 q11EdgeS005G027082F00LogH6 q11EdgeS005G027082F00LogH5 q11EdgeS005G027082F00LogH6_exact hBridge32
theorem q11EdgeS005G027082F00LogH4_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 4 2 = q11EdgeS005G027082F00LogH4 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH4 = N3.frac (523816394167192294375124) (4652897477574536197245491) := by simp only [q11EdgeS005G027082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41876077298170825775209419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (1 : Int) * (41876077298170825775209419 : Int) = (61450069930194452130625 : Int) * 3806916118015529615928129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH5) = N3.frac (61450069930194452130625) (41876077298170825775209419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41876077298170825775209419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4652897477574536197245491 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41876077298170825775209419 + (61450069930194452130625 : Int) * 9) * (4652897477574536197245491 : Int) = (523816394167192294375124 : Int) * 9 * 41876077298170825775209419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH5)) = N3.frac (523816394167192294375124) (4652897477574536197245491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4652897477574536197245491 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4652897477574536197245491 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (523816394167192294375124 : Int) * 4652897477574536197245491 = (523816394167192294375124 : Int) * 4652897477574536197245491 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH5)) = q11EdgeS005G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 4 1 q11EdgeS005G027082F00LogH5 q11EdgeS005G027082F00LogH4 q11EdgeS005G027082F00LogH5_exact hBridge32
theorem q11EdgeS005G027082F00LogH3_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 3 3 = q11EdgeS005G027082F00LogH3 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH3 = N3.frac (17938510281217396981153054070350257757382815323839) (123992332819966121745135857582441508693504577214373) := by simp only [q11EdgeS005G027082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH4 = N3.frac (523816394167192294375124) (4652897477574536197245491) := by simp only [q11EdgeS005G027082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4652897477574536197245491 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17713190402852303106447979654634501241929225316339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (523816394167192294375124 : Int) * (17713190402852303106447979654634501241929225316339 : Int) = (32188554052156267815010630816536645064798572500 : Int) * 3806916118015529615928129 * 4652897477574536197245491 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH4) = N3.frac (32188554052156267815010630816536645064798572500) (17713190402852303106447979654634501241929225316339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17713190402852303106447979654634501241929225316339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (123992332819966121745135857582441508693504577214373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17713190402852303106447979654634501241929225316339 + (32188554052156267815010630816536645064798572500 : Int) * 7) * (123992332819966121745135857582441508693504577214373 : Int) = (17938510281217396981153054070350257757382815323839 : Int) * 7 * 17713190402852303106447979654634501241929225316339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH4)) = N3.frac (17938510281217396981153054070350257757382815323839) (123992332819966121745135857582441508693504577214373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123992332819966121745135857582441508693504577214373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (123992332819966121745135857582441508693504577214373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17938510281217396981153054070350257757382815323839 : Int) * 123992332819966121745135857582441508693504577214373 = (17938510281217396981153054070350257757382815323839 : Int) * 123992332819966121745135857582441508693504577214373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH4)) = q11EdgeS005G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 3 2 q11EdgeS005G027082F00LogH4 q11EdgeS005G027082F00LogH3 q11EdgeS005G027082F00LogH4_exact hBridge32
theorem q11EdgeS005G027082F00LogH2_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 2 4 = q11EdgeS005G027082F00LogH2 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH2 = N3.frac (477540023878796580350079038659045998503270564714790864915208451866316144992) (2360142051613374871961174011909782589188405213281676245355423474508968990585) := by simp only [q11EdgeS005G027082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH3 = N3.frac (17938510281217396981153054070350257757382815323839) (123992332819966121745135857582441508693504577214373) := by simp only [q11EdgeS005G027082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123992332819966121745135857582441508693504577214373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (472028410322674974392234802381956517837681042656335249071084694901793798117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (17938510281217396981153054070350257757382815323839 : Int) * (472028410322674974392234802381956517837681042656335249071084694901793798117 : Int) = (1102322711224321191568847255417896133117904411691123168824751392904469375 : Int) * 3806916118015529615928129 * 123992332819966121745135857582441508693504577214373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH3) = N3.frac (1102322711224321191568847255417896133117904411691123168824751392904469375) (472028410322674974392234802381956517837681042656335249071084694901793798117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (472028410322674974392234802381956517837681042656335249071084694901793798117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2360142051613374871961174011909782589188405213281676245355423474508968990585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 472028410322674974392234802381956517837681042656335249071084694901793798117 + (1102322711224321191568847255417896133117904411691123168824751392904469375 : Int) * 5) * (2360142051613374871961174011909782589188405213281676245355423474508968990585 : Int) = (477540023878796580350079038659045998503270564714790864915208451866316144992 : Int) * 5 * 472028410322674974392234802381956517837681042656335249071084694901793798117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH3)) = N3.frac (477540023878796580350079038659045998503270564714790864915208451866316144992) (2360142051613374871961174011909782589188405213281676245355423474508968990585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2360142051613374871961174011909782589188405213281676245355423474508968990585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2360142051613374871961174011909782589188405213281676245355423474508968990585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (477540023878796580350079038659045998503270564714790864915208451866316144992 : Int) * 2360142051613374871961174011909782589188405213281676245355423474508968990585 = (477540023878796580350079038659045998503270564714790864915208451866316144992 : Int) * 2360142051613374871961174011909782589188405213281676245355423474508968990585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH3)) = q11EdgeS005G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 2 3 q11EdgeS005G027082F00LogH3 q11EdgeS005G027082F00LogH2 q11EdgeS005G027082F00LogH3_exact hBridge32
theorem q11EdgeS005G027082F00LogH1_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 1 5 = q11EdgeS005G027082F00LogH1 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH1 = N3.frac (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031) (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093) := by simp only [q11EdgeS005G027082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH2 = N3.frac (477540023878796580350079038659045998503270564714790864915208451866316144992) (2360142051613374871961174011909782589188405213281676245355423474508968990585) := by simp only [q11EdgeS005G027082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2360142051613374871961174011909782589188405213281676245355423474508968990585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (477540023878796580350079038659045998503270564714790864915208451866316144992 : Int) * (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) = (5868973572363755676371833235687117382513410954554666135340876183369242992935566444524706164716000 : Int) * 3806916118015529615928129 * 2360142051613374871961174011909782589188405213281676245355423474508968990585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH2) = N3.frac (5868973572363755676371833235687117382513410954554666135340876183369242992935566444524706164716000) (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 + (5868973572363755676371833235687117382513410954554666135340876183369242992935566444524706164716000 : Int) * 3) * (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) = (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031 : Int) * 3 * 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH2)) = N3.frac (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031) (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031 : Int) * 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 = (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031 : Int) * 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH2)) = q11EdgeS005G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 1 4 q11EdgeS005G027082F00LogH2 q11EdgeS005G027082F00LogH1 q11EdgeS005G027082F00LogH2_exact hBridge32
theorem q11EdgeS005G027082F00LogH0_exact : hsum (q11EdgeS005G027082F00LogY ^ 2) 0 6 = q11EdgeS005G027082F00LogH0 := by
  have hBridge1 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge8 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082F00LogH0 = N3.frac (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372) (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997) := by simp only [q11EdgeS005G027082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082F00LogH1 = N3.frac (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031) (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093) := by simp only [q11EdgeS005G027082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (61450069930194452130625 : Int) * (604859828045243542612542615834098893019082021487944977645233337827814599157388712142741943167227031 : Int) * (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) = (37168678731345607179714547373868534145055730436114495966151838274342405035212354395557767114357667719114697786851042924375 : Int) * 3806916118015529615928129 * 1796972563418639360808512347795235326909705831600170934529677384933336068493359437094651711007533093 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH1) = N3.frac (37168678731345607179714547373868534145055730436114495966151838274342405035212354395557767114357667719114697786851042924375) (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 + (37168678731345607179714547373868534145055730436114495966151838274342405035212354395557767114357667719114697786851042924375 : Int) * 1) * (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) = (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372 : Int) * 1 * 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH1)) = N3.frac (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372) (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372 : Int) * 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 = (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372 : Int) * 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082F00LogY ^ 2) * q11EdgeS005G027082F00LogH1)) = q11EdgeS005G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 0 5 q11EdgeS005G027082F00LogH1 q11EdgeS005G027082F00LogH0 q11EdgeS005G027082F00LogH1_exact hBridge32
theorem q11EdgeS005G027082F00LogP0_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F00LogP0 := by
  have hBridge1 : q11EdgeS005G027082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082F00LogP1_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F00LogP1 := by
  have hBridge1 : q11EdgeS005G027082F00LogP1 = N3.frac (61450069930194452130625) (3806916118015529615928129) := by simp only [q11EdgeS005G027082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (61450069930194452130625 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP0 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61450069930194452130625 : Int) * 3806916118015529615928129 = (61450069930194452130625 : Int) * 3806916118015529615928129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP0 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 0 q11EdgeS005G027082F00LogP0 q11EdgeS005G027082F00LogP1 q11EdgeS005G027082F00LogP0_exact hBridge19
theorem q11EdgeS005G027082F00LogP2_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F00LogP2 := by
  have hBridge1 : q11EdgeS005G027082F00LogP2 = N3.frac (3776111094425788398949925300843604602062890625) (14492610329606429814366528808337319197942093440641) := by simp only [q11EdgeS005G027082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP1 = N3.frac (61450069930194452130625) (3806916118015529615928129) := by simp only [q11EdgeS005G027082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14492610329606429814366528808337319197942093440641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61450069930194452130625 : Int) * (61450069930194452130625 : Int) * (14492610329606429814366528808337319197942093440641 : Int) = (3776111094425788398949925300843604602062890625 : Int) * 3806916118015529615928129 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP1 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (3776111094425788398949925300843604602062890625) (14492610329606429814366528808337319197942093440641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14492610329606429814366528808337319197942093440641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14492610329606429814366528808337319197942093440641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3776111094425788398949925300843604602062890625 : Int) * 14492610329606429814366528808337319197942093440641 = (3776111094425788398949925300843604602062890625 : Int) * 14492610329606429814366528808337319197942093440641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP1 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 1 q11EdgeS005G027082F00LogP1 q11EdgeS005G027082F00LogP2 q11EdgeS005G027082F00LogP1_exact hBridge19
theorem q11EdgeS005G027082F00LogP3_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F00LogP3 := by
  have hBridge1 : q11EdgeS005G027082F00LogP3 = N3.frac (232042290816647803158643443420237011277468084188967590602277587890625) (55172151855897074928962509369319592994014667323467756384931977326183690689) := by simp only [q11EdgeS005G027082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP2 = N3.frac (3776111094425788398949925300843604602062890625) (14492610329606429814366528808337319197942093440641) := by simp only [q11EdgeS005G027082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (14492610329606429814366528808337319197942093440641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (55172151855897074928962509369319592994014667323467756384931977326183690689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3776111094425788398949925300843604602062890625 : Int) * (61450069930194452130625 : Int) * (55172151855897074928962509369319592994014667323467756384931977326183690689 : Int) = (232042290816647803158643443420237011277468084188967590602277587890625 : Int) * 14492610329606429814366528808337319197942093440641 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP2 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (232042290816647803158643443420237011277468084188967590602277587890625) (55172151855897074928962509369319592994014667323467756384931977326183690689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55172151855897074928962509369319592994014667323467756384931977326183690689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (55172151855897074928962509369319592994014667323467756384931977326183690689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (232042290816647803158643443420237011277468084188967590602277587890625 : Int) * 55172151855897074928962509369319592994014667323467756384931977326183690689 = (232042290816647803158643443420237011277468084188967590602277587890625 : Int) * 55172151855897074928962509369319592994014667323467756384931977326183690689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP2 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 2 q11EdgeS005G027082F00LogP2 q11EdgeS005G027082F00LogP3 q11EdgeS005G027082F00LogP2_exact hBridge19
theorem q11EdgeS005G027082F00LogP4_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F00LogP4 := by
  have hBridge1 : q11EdgeS005G027082F00LogP4 = N3.frac (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625) (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881) := by simp only [q11EdgeS005G027082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP3 = N3.frac (232042290816647803158643443420237011277468084188967590602277587890625) (55172151855897074928962509369319592994014667323467756384931977326183690689) := by simp only [q11EdgeS005G027082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (55172151855897074928962509369319592994014667323467756384931977326183690689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (232042290816647803158643443420237011277468084188967590602277587890625 : Int) * (61450069930194452130625 : Int) * (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 : Int) = (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625 : Int) * 55172151855897074928962509369319592994014667323467756384931977326183690689 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP3 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625) (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625 : Int) * 210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 = (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625 : Int) * 210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP3 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 3 q11EdgeS005G027082F00LogP3 q11EdgeS005G027082F00LogP4 q11EdgeS005G027082F00LogP3_exact hBridge19
theorem q11EdgeS005G027082F00LogP5_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F00LogP5 := by
  have hBridge1 : q11EdgeS005G027082F00LogP5 = N3.frac (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625) (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649) := by simp only [q11EdgeS005G027082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP4 = N3.frac (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625) (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881) := by simp only [q11EdgeS005G027082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14259014997445525430123917518653986542632364130840571599039550216262313045349267730712890625 : Int) * (61450069930194452130625 : Int) * (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 : Int) = (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625 : Int) * 210035754165814990224371573118923609638796785511708291048923330706493826187535518621452797390490881 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP4 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625) (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625 : Int) * 799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 = (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625 : Int) * 799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP4 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 4 q11EdgeS005G027082F00LogP4 q11EdgeS005G027082F00LogP5 q11EdgeS005G027082F00LogP4_exact hBridge19
theorem q11EdgeS005G027082F00LogP6_exact : (q11EdgeS005G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F00LogP6 := by
  have hBridge1 : q11EdgeS005G027082F00LogP6 = N3.frac (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625) (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721) := by simp only [q11EdgeS005G027082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082F00LogP5 = N3.frac (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625) (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649) := by simp only [q11EdgeS005G027082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge10 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge9.trans hBridge8
  have hInt11 : (799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (876217468728719004893575171439099767837311732986741735043475057044691863603457649622158435016212086582183837890625 : Int) * (61450069930194452130625 : Int) * (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 : Int) = (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625 : Int) * 799588497893388505484542605565022775554112637550505424941062583705289704134155145663354547770675720857677649432179725891649 * 3806916118015529615928129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082F00LogP5 * (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625) (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625 : Int) * 3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 = (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625 : Int) * 3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082F00LogP5 * (q11EdgeS005G027082F00LogY ^ 2)) = q11EdgeS005G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00LogY ^ 2) 5 q11EdgeS005G027082F00LogP5 q11EdgeS005G027082F00LogP6 q11EdgeS005G027082F00LogP5_exact hBridge19
def q11EdgeS005G027082F00LogPositive : QI := ⟨((-70225950443 : Rat) / 274877906944), ((-8778243805 : Rat) / 34359738368)⟩
theorem q11EdgeS005G027082F00LogPositive_exact : logPos q11EdgeS005G027082F00LogArgument q11EdgeS005G027082F00LogK = q11EdgeS005G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082F00LogArgument q11EdgeS005G027082F00LogK q11EdgeS005G027082F00LogDown q11EdgeS005G027082F00LogUp q11EdgeS005G027082F00LogY q11EdgeS005G027082F00LogH0 q11EdgeS005G027082F00LogP6 q11EdgeS005G027082F00LogPositive
    q11EdgeS005G027082F00LogDown_exact q11EdgeS005G027082F00LogUp_exact q11EdgeS005G027082F00LogY_exact q11EdgeS005G027082F00LogH0_exact q11EdgeS005G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00LogDown = N3.frac (851620381601) (1099511627776) := by simp only [q11EdgeS005G027082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F00LogUp = N3.frac (425810190801) (549755813888) := by simp only [q11EdgeS005G027082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F00LogY = N3.frac (-247891246175) (1951132009377) := by simp only [q11EdgeS005G027082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082F00LogH0 = N3.frac (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372) (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997) := by simp only [q11EdgeS005G027082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F00LogP6 = N3.frac (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625) (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721) := by simp only [q11EdgeS005G027082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (851620381601 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1951132009377 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-247891246175 : Int) * 1 < (0 : Int) * 1951132009377 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082F00LogY) = N3.frac (247891246175) (1951132009377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-247891246175) (1951132009377))
  have hInt18 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-247891246175 : Int) * (6878092494041447265214134617207952280552463851701549798239687276641820984849650822848702231374583279501467920706610919997372 : Int) * (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) = (-1705018919654848124674477558483885889946083481664937573664455900349032973055645737489578959616948632376937215605747867519011772805052100 : Int) * 1951132009377 * 6840923815310101658034420069834083746407408121265435302273535438367478579814438468453144464260225611782353222919759877072997 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0) = N3.frac (-1705018919654848124674477558483885889946083481664937573664455900349032973055645737489578959616948632376937215605747867519011772805052100) (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1705018919654848124674477558483885889946083481664937573664455900349032973055645737489578959616948632376937215605747867519011772805052100 : Int) * (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) = (-3410037839309696249348955116967771779892166963329875147328911800698065946111291474979157919233897264753874431211495735038023545610104200 : Int) * 1 * 13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) = N3.frac (-3410037839309696249348955116967771779892166963329875147328911800698065946111291474979157919233897264753874431211495735038023545610104200) (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5939180162240442429529947669380504530340302245095312686027223417489482400209962125056831448097166660701774662693508182175414468007064819086291871531055760598817 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (247891246175 : Int) * (53843624727437753403715350213272904963309503452532675496122656870862867105580878107799368139371576838086629577147472562849521636962890625 : Int) * (5939180162240442429529947669380504530340302245095312686027223417489482400209962125056831448097166660701774662693508182175414468007064819086291871531055760598817 : Int) = (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 1951132009377 * 3043966340410167049437870552480094816616432486209556945834627250436250685688738355658936395427536466409123122974335236183442718542324377497225294721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) = N3.frac (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375) (5939180162240442429529947669380504530340302245095312686027223417489482400209962125056831448097166660701774662693508182175414468007064819086291871531055760598817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1951132009377 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-247891246175 : Int) * (-247891246175 : Int) * (3806916118015529615928129 : Int) = (61450069930194452130625 : Int) * 1951132009377 * 1951132009377 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) = N3.frac (61450069930194452130625) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082F00LogY ^ 2) = (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogY) := pow_two q11EdgeS005G027082F00LogY
  have hBridge39 : (q11EdgeS005G027082F00LogY ^ 2) = N3.frac (61450069930194452130625) (3806916118015529615928129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3806916118015529615928129 - (61450069930194452130625 : Int) * 1) * (3806916118015529615928129 : Int) = (3745466048085335163797504 : Int) * 1 * 3806916118015529615928129 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2)) = N3.frac (3745466048085335163797504) (3806916118015529615928129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5939180162240442429529947669380504530340302245095312686027223417489482400209962125056831448097166660701774662693508182175414468007064819086291871531055760598817 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3806916118015529615928129 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5843311741454762796320065132960469196472100771849233535935020126979893206079623653228631308504234158772920088383019868579262583795577433588642713965315271688192 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3745466048085335163797504 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 3806916118015529615928129 * (5843311741454762796320065132960469196472100771849233535935020126979893206079623653228631308504234158772920088383019868579262583795577433588642713965315271688192 : Int) = (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 5939180162240442429529947669380504530340302245095312686027223417489482400209962125056831448097166660701774662693508182175414468007064819086291871531055760598817 * (3745466048085335163797504 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))) = N3.frac (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375) (5843311741454762796320065132960469196472100771849233535935020126979893206079623653228631308504234158772920088383019868579262583795577433588642713965315271688192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5843311741454762796320065132960469196472100771849233535935020126979893206079623653228631308504234158772920088383019868579262583795577433588642713965315271688192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * (2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 : Int) = (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 1 * 5843311741454762796320065132960469196472100771849233535935020126979893206079623653228631308504234158772920088383019868579262583795577433588642713965315271688192 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2)))) = N3.frac (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375) (2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G027082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G027082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G027082F00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((425810190801 : Int) * 1099511627776 - (851620381601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (851620381601 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (851620381601 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (851620381601 : Int) = (1 : Int) * 1099511627776 * (851620381601 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) / q11EdgeS005G027082F00LogDown) = N3.frac (1) (851620381601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3410037839309696249348955116967771779892166963329875147328911800698065946111291474979157919233897264753874431211495735038023545610104200 : Int) * 2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 - (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869) * (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) = (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225 : Int) * 13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 * 2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) = N3.frac (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225) (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225 : Int) * 1 + (0 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) * (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) = (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogK : Rat) * L2.lo)) = N3.frac (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225) (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3410037839309696249348955116967771779892166963329875147328911800698065946111291474979157919233897264753874431211495735038023545610104200 : Int) * 2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 + (13347363232263589405989346039344772436717135463068789888640731792370122174335859171393161354946411263768060808484700275356388927589356899261474609375 : Int) * 13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869) * (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) = (-5224983115742327037843413848666420793362315043414309688017871521153326349153812038993153411850091584816394583241139181123727232875892902407964290552898144063975 : Int) * 13347545429760971884406837347084272483129582312523137265301554576351757021962351600749910183526118159736261970225003099791779149917492869 * 2921655870727381398160032566480234598236050385924616767967510063489946603039811826614315654252117079386460044191509934289631291897788716794321356982657635844096 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) = N3.frac (-5224983115742327037843413848666420793362315043414309688017871521153326349153812038993153411850091584816394583241139181123727232875892902407964290552898144063975) (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (851620381601 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5224983115742327037843413848666420793362315043414309688017871521153326349153812038993153411850091584816394583241139181123727232875892902407964290552898144063975 : Int) * 851620381601 + (1 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) * (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) = (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 * 851620381601 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) / q11EdgeS005G027082F00LogDown)) = N3.frac (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503) (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503 : Int) * 1 + (0 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) * (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Int) = (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) / q11EdgeS005G027082F00LogDown)) + ((q11EdgeS005G027082F00LogK : Rat) * L2.hi)) = N3.frac (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503) (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Nat) := by decide +kernel
  have hInt114 : (-280903801772 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 ≤ (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-5224983115929190123095104100350271637913141857528349584500834579594296594246993749433855440249595843785644340933892032442513036730882347394215287142558788595225 : Int) * 1099511627776 < ((-280903801772 : Int)+1) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogK : Rat) * L2.lo))) = N3.frac (-280903801772) 1099511627776 := root129_rdn_cert (-280903801772 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 : Nat) := by decide +kernel
  have hInt118 : ((-280903801760 : Int)-1) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 < (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-5224983115718312122821483783022606359436233174081878634758847587146397989713497420456975380847734428984836145114775694062705247052431021728309759446640042070503 : Int) * 1099511627776 ≤ (-280903801760 : Int) * 20451591095091669787120227965361642187652352701472317375772570444429626221278682786300209579764819555705220309340569540027419043284521017560249498878603450908672 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) / q11EdgeS005G027082F00LogDown)) + ((q11EdgeS005G027082F00LogK : Rat) * L2.hi))) = N3.frac (-280903801760) 1099511627776 := root129_rup_cert (-280903801760 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082F00LogPositive.lo = N3.frac (-70225950443) (274877906944) := by simp only [q11EdgeS005G027082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082F00LogPositive.hi = N3.frac (-8778243805) (34359738368) := by simp only [q11EdgeS005G027082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-280903801772 : Int) * 274877906944 = (-70225950443 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogK : Rat) * L2.lo))) = q11EdgeS005G027082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-280903801760 : Int) * 34359738368 = (-8778243805 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082F00LogY * q11EdgeS005G027082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082F00LogY) * q11EdgeS005G027082F00LogP6) / ((1 : Rat) - (q11EdgeS005G027082F00LogY ^ 2))))) + ((q11EdgeS005G027082F00LogUp - q11EdgeS005G027082F00LogDown) / q11EdgeS005G027082F00LogDown)) + ((q11EdgeS005G027082F00LogK : Rat) * L2.hi))) = q11EdgeS005G027082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082F00LogValue : QI := ⟨((-70225950443 : Rat) / 274877906944), ((-8778243805 : Rat) / 34359738368)⟩
theorem q11EdgeS005G027082F00LogValue_exact : logI q11EdgeS005G027082F00LogArgument = q11EdgeS005G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082F00LogArgument q11EdgeS005G027082F00LogK q11EdgeS005G027082F00LogPositive q11EdgeS005G027082F00LogValue q11EdgeS005G027082F00LogK_exact q11EdgeS005G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00LogArgument = N3.frac (145480321720347991255542893570525049956815321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (145480321720347991255542893570525049956815321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F00LogPositive.lo = N3.frac (-70225950443) (274877906944) := by simp only [q11EdgeS005G027082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082F00LogPositive.hi = N3.frac (-8778243805) (34359738368) := by simp only [q11EdgeS005G027082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082F00LogValue.lo = N3.frac (-70225950443) (274877906944) := by simp only [q11EdgeS005G027082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082F00LogValue.hi = N3.frac (-8778243805) (34359738368) := by simp only [q11EdgeS005G027082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-70225950443 : Int) * 274877906944 = (-70225950443 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082F00LogPositive.lo = q11EdgeS005G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-8778243805 : Int) * 34359738368 = (-8778243805 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082F00LogPositive.hi = q11EdgeS005G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082F00AtanMagnitude : Rat := ((7989758739834304917861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F00AtanReduced : Rat := ((7989758739834304917861 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082F00AtanRatio : Rat := ((4851901341112219671444 : Rat) / 60112121043802914753583)
def q11EdgeS005G027082F00AtanDown : Rat := ((44373096879 : Rat) / 549755813888)
def q11EdgeS005G027082F00AtanUp : Rat := ((88746193759 : Rat) / 1099511627776)
def q11EdgeS005G027082F00AtanIndex : Nat := 3
theorem q11EdgeS005G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082F00AtanArgument = q11EdgeS005G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082F00AtanArgument = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9035711206075000000000 ≤ (7989758739834304917861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F00AtanMagnitude = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7989758739834304917861 : Int) * 9035711206075000000000 = (7989758739834304917861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F00AtanArgument = q11EdgeS005G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082F00AtanMagnitude = q11EdgeS005G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G027082F00AtanMagnitude = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7989758739834304917861 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082F00AtanReduced = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7989758739834304917861 : Int) * 9035711206075000000000 = (7989758739834304917861 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082F00AtanMagnitude = q11EdgeS005G027082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082F00AtanIndex_exact : atIdx q11EdgeS005G027082F00AtanReduced = q11EdgeS005G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G027082F00AtanReduced = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9035711206075000000000 ≤ (7989758739834304917861 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9035711206075000000000 ≤ (7989758739834304917861 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9035711206075000000000 ≤ (7989758739834304917861 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082F00AtanIndex]
theorem q11EdgeS005G027082F00AtanRatio_exact : (q11EdgeS005G027082F00AtanReduced - (q11EdgeS005G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082F00AtanReduced * ((q11EdgeS005G027082F00AtanIndex : Rat) / 4)) = q11EdgeS005G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G027082F00AtanReduced = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7989758739834304917861 : Int) * 4 - (3 : Int) * 9035711206075000000000) * (9035711206075000000000 : Int) = (1212975335278054917861 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082F00AtanReduced - ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1212975335278054917861) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7989758739834304917861 : Int) * (3 : Int) * (36142844824300000000000 : Int) = (23969276219502914753583 : Int) * 9035711206075000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082F00AtanReduced * ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (23969276219502914753583) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36142844824300000000000 + (23969276219502914753583 : Int) * 1) * (36142844824300000000000 : Int) = (60112121043802914753583 : Int) * 1 * 36142844824300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082F00AtanReduced * ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (60112121043802914753583) (36142844824300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36142844824300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60112121043802914753583 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60112121043802914753583 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1212975335278054917861 : Int) * 36142844824300000000000 * (60112121043802914753583 : Int) = (4851901341112219671444 : Int) * 9035711206075000000000 * (60112121043802914753583 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082F00AtanReduced - ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F00AtanReduced * ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4851901341112219671444) (60112121043802914753583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082F00AtanRatio = N3.frac (4851901341112219671444) (60112121043802914753583) := by simp only [q11EdgeS005G027082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (60112121043802914753583 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (60112121043802914753583 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4851901341112219671444 : Int) * 60112121043802914753583 = (4851901341112219671444 : Int) * 60112121043802914753583 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082F00AtanReduced - ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082F00AtanReduced * ((q11EdgeS005G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082F00AtanDown_exact : rdn q11EdgeS005G027082F00AtanRatio = q11EdgeS005G027082F00AtanDown := by
  have hBridge1 : q11EdgeS005G027082F00AtanRatio = N3.frac (4851901341112219671444) (60112121043802914753583) := by simp only [q11EdgeS005G027082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60112121043802914753583 : Nat) := by decide +kernel
  have hInt3 : (88746193758 : Int) * 60112121043802914753583 ≤ (4851901341112219671444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4851901341112219671444 : Int) * 1099511627776 < ((88746193758 : Int)+1) * 60112121043802914753583 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082F00AtanRatio) = N3.frac (88746193758) 1099511627776 := root129_rdn_cert (88746193758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88746193758 : Int) * 549755813888 = (44373096879 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082F00AtanRatio) = q11EdgeS005G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082F00AtanUp_exact : rup q11EdgeS005G027082F00AtanRatio = q11EdgeS005G027082F00AtanUp := by
  have hBridge1 : q11EdgeS005G027082F00AtanRatio = N3.frac (4851901341112219671444) (60112121043802914753583) := by simp only [q11EdgeS005G027082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60112121043802914753583 : Nat) := by decide +kernel
  have hInt3 : ((88746193759 : Int)-1) * 60112121043802914753583 < (4851901341112219671444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4851901341112219671444 : Int) * 1099511627776 ≤ (88746193759 : Int) * 60112121043802914753583 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082F00AtanRatio) = N3.frac (88746193759) 1099511627776 := root129_rup_cert (88746193759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082F00AtanUp = N3.frac (88746193759) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (88746193759 : Int) * 1099511627776 = (88746193759 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082F00AtanRatio) = q11EdgeS005G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082F00AtanH0 : Rat := ((968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G027082F00AtanH1 : Rat := ((3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G027082F00AtanH2 : Rat := ((2115895790171896286544045765505150550086148516639713031228674763403857213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G027082F00AtanH3 : Rat := ((999718229212668161555027632577072761265923492551 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G027082F00AtanH4 : Rat := ((3306825258400532154576215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082F00AtanP1 : Rat := ((1968971726633119540641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082F00AtanP2 : Rat := ((3876849660280608025801314185473470850690881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082F00AtanP3 : Rat := ((7633407369499731704942541581295489941136593195111920076207594721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082F00AtanP4 : Rat := ((15029963288417865858920933119156115820664198654356808048749464637347916529115016556161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082F00AtanP5 : Rat := ((29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082F00AtanP6 : Rat := ((58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082F00AtanH6_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 6 0 = q11EdgeS005G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082F00AtanH5_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 5 1 = q11EdgeS005G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1968971726633119540641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH6)) = q11EdgeS005G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 5 0 q11EdgeS005G027082F00AtanH6 q11EdgeS005G027082F00AtanH5 q11EdgeS005G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_73c484aedfbca877 : q11EdgeS005G027082F00AtanH4 = N3.frac (3306825258400532154576215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanH4_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 4 2 = q11EdgeS005G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH4 = N3.frac (3306825258400532154576215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73c484aedfbca877
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1968971726633119540641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1968971726633119540641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH5) = N3.frac (-1968971726633119540641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1968971726633119540641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306825258400532154576215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH5)) = N3.frac (3306825258400532154576215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306825258400532154576215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306825258400532154576215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH5)) = q11EdgeS005G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 4 1 q11EdgeS005G027082F00AtanH5 q11EdgeS005G027082F00AtanH4 q11EdgeS005G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c26b355ed45c4a6c : q11EdgeS005G027082F00AtanH3 = N3.frac (999718229212668161555027632577072761265923492551) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanH3_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 3 3 = q11EdgeS005G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH3 = N3.frac (999718229212668161555027632577072761265923492551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c26b355ed45c4a6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH4 = N3.frac (3306825258400532154576215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73c484aedfbca877
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1968971726633119540641 : Int) * (3306825258400532154576215 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-723449493189656387143669987910259249647161535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH4) = N3.frac (-723449493189656387143669987910259249647161535) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-723449493189656387143669987910259249647161535 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999718229212668161555027632577072761265923492551 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH4)) = N3.frac (999718229212668161555027632577072761265923492551) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999718229212668161555027632577072761265923492551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999718229212668161555027632577072761265923492551 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH4)) = q11EdgeS005G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 3 2 q11EdgeS005G027082F00AtanH4 q11EdgeS005G027082F00AtanH3 q11EdgeS005G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f43845fad8db568a : q11EdgeS005G027082F00AtanH2 = N3.frac (2115895790171896286544045765505150550086148516639713031228674763403857213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanH2_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 2 4 = q11EdgeS005G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH2 = N3.frac (2115895790171896286544045765505150550086148516639713031228674763403857213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f43845fad8db568a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH3 = N3.frac (999718229212668161555027632577072761265923492551) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c26b355ed45c4a6c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1968971726633119540641 : Int) * (999718229212668161555027632577072761265923492551 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1968416927919471997171808015234657853758609357753205552276539505265191 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH3) = N3.frac (-1968416927919471997171808015234657853758609357753205552276539505265191) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1968416927919471997171808015234657853758609357753205552276539505265191 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2115895790171896286544045765505150550086148516639713031228674763403857213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH3)) = N3.frac (2115895790171896286544045765505150550086148516639713031228674763403857213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2115895790171896286544045765505150550086148516639713031228674763403857213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2115895790171896286544045765505150550086148516639713031228674763403857213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH3)) = q11EdgeS005G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 2 3 q11EdgeS005G027082F00AtanH3 q11EdgeS005G027082F00AtanH2 q11EdgeS005G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f5933dcc6bf8119 : q11EdgeS005G027082F00AtanH1 = N3.frac (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanH1_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 1 5 = q11EdgeS005G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH1 = N3.frac (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f5933dcc6bf8119
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH2 = N3.frac (2115895790171896286544045765505150550086148516639713031228674763403857213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f43845fad8db568a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1968971726633119540641 : Int) * (2115895790171896286544045765505150550086148516639713031228674763403857213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4166138987350507438727477065294327504963275413090526299074854308821494625771599074262114493533 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH2) = N3.frac (-4166138987350507438727477065294327504963275413090526299074854308821494625771599074262114493533) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4166138987350507438727477065294327504963275413090526299074854308821494625771599074262114493533 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH2)) = N3.frac (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH2)) = q11EdgeS005G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 1 4 q11EdgeS005G027082F00AtanH2 q11EdgeS005G027082F00AtanH1 q11EdgeS005G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6c2e1a637b5546bc : q11EdgeS005G027082F00AtanH0 = N3.frac (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanH0_exact : hsum (-q11EdgeS005G027082F00AtanDown ^ 2) 0 6 = q11EdgeS005G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge8 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (-1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082F00AtanH0 = N3.frac (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c2e1a637b5546bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082F00AtanH1 = N3.frac (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f5933dcc6bf8119
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1968971726633119540641 : Int) * (3199825836278379656285705681598170002336833771836163250905943480087420650597476654960183982576361 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2100122200594102290638641355337253559110178941244354213177777892723877144168204411130157233144348127387559208008462467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH1) = N3.frac (-2100122200594102290638641355337253559110178941244354213177777892723877144168204411130157233144348127387559208008462467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2100122200594102290638641355337253559110178941244354213177777892723877144168204411130157233144348127387559208008462467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH1)) = N3.frac (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082F00AtanDown ^ 2)) * q11EdgeS005G027082F00AtanH1)) = q11EdgeS005G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082F00AtanDown ^ 2) 0 5 q11EdgeS005G027082F00AtanH1 q11EdgeS005G027082F00AtanH0 q11EdgeS005G027082F00AtanH1_exact hBridge33
theorem q11EdgeS005G027082F00AtanP0_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_68482f3b1dc1701b : q11EdgeS005G027082F00AtanP1 = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP1_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP1 = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68482f3b1dc1701b
  have hBridge2 : q11EdgeS005G027082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP0 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1968971726633119540641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1968971726633119540641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP0 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 0 q11EdgeS005G027082F00AtanP0 q11EdgeS005G027082F00AtanP1 q11EdgeS005G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5b7408ae1b293e3 : q11EdgeS005G027082F00AtanP2 = N3.frac (3876849660280608025801314185473470850690881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP2_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP2 = N3.frac (3876849660280608025801314185473470850690881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5b7408ae1b293e3
  have hBridge2 : q11EdgeS005G027082F00AtanP1 = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68482f3b1dc1701b
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1968971726633119540641 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3876849660280608025801314185473470850690881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP1 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (3876849660280608025801314185473470850690881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3876849660280608025801314185473470850690881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3876849660280608025801314185473470850690881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP1 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 1 q11EdgeS005G027082F00AtanP1 q11EdgeS005G027082F00AtanP2 q11EdgeS005G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c2d8115e10e8025 : q11EdgeS005G027082F00AtanP3 = N3.frac (7633407369499731704942541581295489941136593195111920076207594721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP3_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP3 = N3.frac (7633407369499731704942541581295489941136593195111920076207594721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c2d8115e10e8025
  have hBridge2 : q11EdgeS005G027082F00AtanP2 = N3.frac (3876849660280608025801314185473470850690881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5b7408ae1b293e3
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3876849660280608025801314185473470850690881 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7633407369499731704942541581295489941136593195111920076207594721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP2 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (7633407369499731704942541581295489941136593195111920076207594721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7633407369499731704942541581295489941136593195111920076207594721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7633407369499731704942541581295489941136593195111920076207594721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP2 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 2 q11EdgeS005G027082F00AtanP2 q11EdgeS005G027082F00AtanP3 q11EdgeS005G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c2d785e53f6a4f1a : q11EdgeS005G027082F00AtanP4 = N3.frac (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP4_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP4 = N3.frac (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c2d785e53f6a4f1a
  have hBridge2 : q11EdgeS005G027082F00AtanP3 = N3.frac (7633407369499731704942541581295489941136593195111920076207594721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c2d8115e10e8025
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7633407369499731704942541581295489941136593195111920076207594721 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP3 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP3 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 3 q11EdgeS005G027082F00AtanP3 q11EdgeS005G027082F00AtanP4 q11EdgeS005G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd433258bab7a8f4 : q11EdgeS005G027082F00AtanP5 = N3.frac (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP5_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP5 = N3.frac (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dd433258bab7a8f4
  have hBridge2 : q11EdgeS005G027082F00AtanP4 = N3.frac (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c2d785e53f6a4f1a
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15029963288417865858920933119156115820664198654356808048749464637347916529115016556161 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP4 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP4 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 4 q11EdgeS005G027082F00AtanP4 q11EdgeS005G027082F00AtanP5 q11EdgeS005G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ea817eb5ad52c4a : q11EdgeS005G027082F00AtanP6 = N3.frac (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanP6_exact : (q11EdgeS005G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G027082F00AtanP6 = N3.frac (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ea817eb5ad52c4a
  have hBridge2 : q11EdgeS005G027082F00AtanP5 = N3.frac (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dd433258bab7a8f4
  have hBridge3 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44373096879 : Int) * (44373096879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1968971726633119540641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082F00AtanDown ^ 2) = (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanDown) := pow_two q11EdgeS005G027082F00AtanDown
  have hBridge10 : (q11EdgeS005G027082F00AtanDown ^ 2) = N3.frac (1968971726633119540641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29593572767228524602490235209412959119208297056820511951157678173710163856527909966514610488177762098439201 : Int) * (1968971726633119540641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082F00AtanP5 * (q11EdgeS005G027082F00AtanDown ^ 2)) = N3.frac (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082F00AtanP5 * (q11EdgeS005G027082F00AtanDown ^ 2)) = q11EdgeS005G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082F00AtanDown ^ 2) 5 q11EdgeS005G027082F00AtanP5 q11EdgeS005G027082F00AtanP6 q11EdgeS005G027082F00AtanP5_exact hBridge19
def q11EdgeS005G027082F00AtanSeries : QI := ⟨((168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609 : Rat) / (5005 * 2 ^ 507)), ((168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G027082F00AtanShifted : QI := ⟨((144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Rat) / (477313995361328125 * 2 ^ 507)), ((144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082F00AtanPositive : QI := ⟨((144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Rat) / (477313995361328125 * 2 ^ 507)), ((144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G027082F00AtanValue : QI := ⟨((796091174523 : Rat) / 1099511627776), ((796091174525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_186edb4c43081238 : q11EdgeS005G027082F00AtanSeries.lo = N3.frac (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d71c3b35f6a76213 : q11EdgeS005G027082F00AtanSeries.hi = N3.frac (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanSeries_exact : atser q11EdgeS005G027082F00AtanRatio = q11EdgeS005G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082F00AtanRatio q11EdgeS005G027082F00AtanDown q11EdgeS005G027082F00AtanUp q11EdgeS005G027082F00AtanH0 q11EdgeS005G027082F00AtanP6 q11EdgeS005G027082F00AtanSeries
    q11EdgeS005G027082F00AtanDown_exact q11EdgeS005G027082F00AtanUp_exact q11EdgeS005G027082F00AtanH0_exact q11EdgeS005G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00AtanDown = N3.frac (44373096879) (549755813888) := by simp only [q11EdgeS005G027082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082F00AtanUp = N3.frac (88746193759) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082F00AtanH0 = N3.frac (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c2e1a637b5546bc
  have hBridge7 : q11EdgeS005G027082F00AtanP6 = N3.frac (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ea817eb5ad52c4a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (44373096879 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (44373096879 : Int) * (968765310478565865499916906712201390598054596683024251685068171587890707305523065054117363287219973262087754473151483773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (42987116974879917002810296667990517676365996367547107174728008975588869618531808017415369138979849776142409587036716393901925444467 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) = N3.frac (42987116974879917002810296667990517676365996367547107174728008975588869618531808017415369138979849776142409587036716393901925444467) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44373096879 : Int) * (58268908068732813519312393033424590404186577526314272480884636094346028985830065997458666204320606717871360999946133160187067841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) = N3.frac (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat)) = N3.frac (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((42987116974879917002810296667990517676365996367547107174728008975588869618531808017415369138979849776142409587036716393901925444467 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) - ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat))) = N3.frac (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((42987116974879917002810296667990517676365996367547107174728008975588869618531808017415369138979849776142409587036716393901925444467 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2585571902767425925058689753537474035145864771766587384594697633037076528337179636736197163282441490268164122310192080498415187071638368239 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (168896765770612582980446521335982830425128230592248580044394058187725587203451389507354868362800335533781057504398516874978478947268092373282141425294038639 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) + ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat))) = N3.frac (168896765770612582980446521335982830425128230592248580044394058187725587203451389507354868362800335533781057504398516874978478947268092373282141425294038639) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((88746193759 : Int) * 549755813888 - (44373096879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082F00AtanUp - q11EdgeS005G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((168896765770612582980446521335982830425128230592248580044394058187725587203451389507354868362800335533781057504398516874978478947268092373282141425294038639 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) + ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F00AtanUp - q11EdgeS005G027082F00AtanDown)) = N3.frac (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082F00AtanSeries.lo = N3.frac (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186edb4c43081238
  have hBridge52 : q11EdgeS005G027082F00AtanSeries.hi = N3.frac (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d71c3b35f6a76213
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) - ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat))) = q11EdgeS005G027082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanH0) + ((q11EdgeS005G027082F00AtanDown * q11EdgeS005G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G027082F00AtanUp - q11EdgeS005G027082F00AtanDown)) = q11EdgeS005G027082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fac39e0737b8d482 : q11EdgeS005G027082F00AtanShifted.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc8823bf06a1b91f : q11EdgeS005G027082F00AtanShifted.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanShifted_exact : atanS q11EdgeS005G027082F00AtanReduced = q11EdgeS005G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082F00AtanReduced q11EdgeS005G027082F00AtanRatio q11EdgeS005G027082F00AtanIndex q11EdgeS005G027082F00AtanSeries q11EdgeS005G027082F00AtanShifted
    q11EdgeS005G027082F00AtanIndex_exact q11EdgeS005G027082F00AtanRatio_exact q11EdgeS005G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082F00AtanSeries.lo = N3.frac (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186edb4c43081238
  have hBridge9 : q11EdgeS005G027082F00AtanSeries.hi = N3.frac (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d71c3b35f6a76213
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (168896765770610592090081390418020535234018006737241517728519797915439449286273950958428048734480048661965330024451010388604300099366108593588096263750494609 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082F00AtanSeries.lo) = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (168896765772519852449969414538871611447481111129391125662562781406725841180859224657842286200776670012032128954063425784922648887159659404321550344722503279 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082F00AtanSeries.hi) = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082F00AtanShifted.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fac39e0737b8d482
  have hBridge21 : q11EdgeS005G027082F00AtanShifted.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc8823bf06a1b91f
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082F00AtanSeries.lo) = q11EdgeS005G027082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082F00AtanSeries.hi) = q11EdgeS005G027082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c428bde8af39dd21 : q11EdgeS005G027082F00AtanPositive.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31d81bd4dc641499 : q11EdgeS005G027082F00AtanPositive.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082F00AtanPositive_exact : atanP q11EdgeS005G027082F00AtanMagnitude = q11EdgeS005G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082F00AtanMagnitude q11EdgeS005G027082F00AtanReduced q11EdgeS005G027082F00AtanShifted q11EdgeS005G027082F00AtanPositive
    q11EdgeS005G027082F00AtanReduced_exact q11EdgeS005G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00AtanMagnitude = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7989758739834304917861 : Int) * 1 ≤ (1 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F00AtanShifted.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fac39e0737b8d482
  have hBridge10 : q11EdgeS005G027082F00AtanShifted.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc8823bf06a1b91f
  have hBridge11 : q11EdgeS005G027082F00AtanPositive.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c428bde8af39dd21
  have hBridge12 : q11EdgeS005G027082F00AtanPositive.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31d81bd4dc641499
  have hInt13 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082F00AtanShifted.lo = q11EdgeS005G027082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082F00AtanShifted.hi = q11EdgeS005G027082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082F00AtanValue_exact : atanI q11EdgeS005G027082F00AtanArgument = q11EdgeS005G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082F00AtanArgument q11EdgeS005G027082F00AtanMagnitude q11EdgeS005G027082F00AtanPositive q11EdgeS005G027082F00AtanValue
    q11EdgeS005G027082F00AtanMagnitude_exact q11EdgeS005G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00AtanArgument = N3.frac (7989758739834304917861) (9035711206075000000000) := by simp only [q11EdgeS005G027082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9035711206075000000000 ≤ (7989758739834304917861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082F00AtanPositive.lo = N3.frac (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c428bde8af39dd21
  have hBridge10 : q11EdgeS005G027082F00AtanPositive.hi = N3.frac (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31d81bd4dc641499
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (796091174523 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180136326539969720601287141572858749500105647483160810638954438222775193952673287146041918516285346462703267876885780224441708405899145647441416668853632196069056397180928 rfl
  have hInt13 : (144802130901914321537547341075017685605111113431513498346325886056790088338450085531279304774239858213753115254947729741060941621356353795729556728122369070158970891676353 : Int) * 1099511627776 < ((796091174523 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19855372587474005709943503356610656711372543928527901169686593238664621123076177541345371670374203177679884638476013664732270708018779062420757166410367803930943602819071 rfl
  have hBridge14 : (rdn q11EdgeS005G027082F00AtanPositive.lo) = N3.frac (796091174523) 1099511627776 := root129_rdn_cert (796091174523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((796091174525 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180345086745413670993913996194518404795069372511752196100415732360723627865253488255192949867980002673714636327547631632700677628190547098116662683586003470290053907873791 rfl
  have hInt17 : (144802130902096402794603109000269995455905748654856893680085103610087457429609891733354437584987511417422397889831618237036006169191992880986590936821172465259152889730367 : Int) * 1099511627776 ≤ (796091174525 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19646612382030055317316648734951001416408818899936515708225299100716187210495976432194340318679546966668516187814162256473301485727377611745511151677996529709946092126208 rfl
  have hBridge18 : (rup q11EdgeS005G027082F00AtanPositive.hi) = N3.frac (796091174525) 1099511627776 := root129_rup_cert (796091174525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G027082F00AtanValue.lo = N3.frac (796091174523) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G027082F00AtanValue.hi = N3.frac (796091174525) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (796091174523 : Int) * 1099511627776 = (796091174523 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G027082F00AtanPositive.lo) = q11EdgeS005G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (796091174525 : Int) * 1099511627776 = (796091174525 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G027082F00AtanPositive.hi) = q11EdgeS005G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G027082F00 : EV := ⟨⟨((-99006189011 : Rat) / 549755813888), ((-6187886813 : Rat) / 34359738368)⟩, ⟨((-70225950443 : Rat) / 549755813888), ((-8778243805 : Rat) / 68719476736)⟩, ⟨((796091174523 : Rat) / 1099511627776), ((796091174525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082F00AtU_exact : edge q11EdgeS005G027082F00U q11EdgeS005G027082Y = q11EdgeS005G027082F00 := by
  refine q11Edge082_exact q11EdgeS005G027082F00U q11EdgeS005G027082Y q11EdgeS005G027082F00LogArgument q11EdgeS005G027082F00AtanArgument q11EdgeS005G027082F00LogValue q11EdgeS005G027082F00AtanValue q11EdgeS005G027082F00
    q11EdgeS005G027082F00LogArgument_exact q11EdgeS005G027082F00AtanArgument_exact q11EdgeS005G027082F00LogValue_exact q11EdgeS005G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082F00U = N3.frac (7989758739834304917861) (13704999256244439445000) := by simp only [q11EdgeS005G027082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 13704999256244439445000 ≤ (7989758739834304917861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082F00LogValue.lo = N3.frac (-70225950443) (274877906944) := by simp only [q11EdgeS005G027082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082F00LogValue.hi = N3.frac (-8778243805) (34359738368) := by simp only [q11EdgeS005G027082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-70225950443 : Int) * (549755813888 : Int) = (-70225950443 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) = N3.frac (-70225950443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-8778243805 : Int) * (68719476736 : Int) = (-8778243805 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) = N3.frac (-8778243805) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082F00AtanValue.lo = N3.frac (796091174523) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082F00AtanValue.hi = N3.frac (796091174525) (1099511627776) := by simp only [q11EdgeS005G027082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-70225950443 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-619981764331 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (-619981764331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7989758739834304917861 : Int) * (-619981764331 : Int) * (7534403020451096473360306012160000 : Int) = (-4953504720101499573574492814615991 : Int) * 13704999256244439445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (-4953504720101499573574492814615991) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (796091174523 : Int) * (47090018877819352958501912576 : Int) = (22478906083421498883835078125 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.lo) = N3.frac (22478906083421498883835078125) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4953504720101499573574492814615991 : Int) * 47090018877819352958501912576 + (22478906083421498883835078125 : Int) * 7534403020451096473360306012160000) * (7534403020451096473360306012160000 : Int) = (-1356879746754059752160880314615991 : Int) * 7534403020451096473360306012160000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.lo)) = N3.frac (-1356879746754059752160880314615991) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-8778243805 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-77497720541 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (-77497720541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (941800377556387059170038251520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7989758739834304917861 : Int) * (-77497720541 : Int) * (941800377556387059170038251520000 : Int) = (-619188090009691287169373737482801 : Int) * 13704999256244439445000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (-619188090009691287169373737482801) (941800377556387059170038251520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (796091174525 : Int) * (47090018877819352958501912576 : Int) = (22478906083477972078873046875 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.hi) = N3.frac (22478906083477972078873046875) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (941800377556387059170038251520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (941800377556387059170038251520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-619188090009691287169373737482801 : Int) * 47090018877819352958501912576 + (22478906083477972078873046875 : Int) * 941800377556387059170038251520000) * (941800377556387059170038251520000 : Int) = (-169609968340131845591912799982801 : Int) * 941800377556387059170038251520000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.hi)) = N3.frac (-169609968340131845591912799982801) (941800377556387059170038251520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7534403020451096473360306012160000 : Nat) := by decide +kernel
  have hInt79 : (-198012378022 : Int) * 7534403020451096473360306012160000 ≤ (-1356879746754059752160880314615991 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1356879746754059752160880314615991 : Int) * 1099511627776 < ((-198012378022 : Int)+1) * 7534403020451096473360306012160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.lo))) = N3.frac (-198012378022) 1099511627776 := root129_rdn_cert (-198012378022 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (941800377556387059170038251520000 : Nat) := by decide +kernel
  have hInt83 : ((-198012378016 : Int)-1) * 941800377556387059170038251520000 < (-169609968340131845591912799982801 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-169609968340131845591912799982801 : Int) * 1099511627776 ≤ (-198012378016 : Int) * 941800377556387059170038251520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.hi))) = N3.frac (-198012378016) 1099511627776 := root129_rup_cert (-198012378016 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082F00.g.lo = N3.frac (-99006189011) (549755813888) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-198012378022 : Int) * 549755813888 = (-99006189011 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.lo))) = q11EdgeS005G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082F00.g.hi = N3.frac (-6187886813) (34359738368) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-198012378016 : Int) * 34359738368 = (-6187886813 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082F00AtanValue.hi))) = q11EdgeS005G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082F00.l.lo = N3.frac (-70225950443) (549755813888) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-70225950443 : Int) * 549755813888 = (-70225950443 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.lo) = q11EdgeS005G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082F00.l.hi = N3.frac (-8778243805) (68719476736) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-8778243805 : Int) * 68719476736 = (-8778243805 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082F00LogValue.hi) = q11EdgeS005G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082F00.a.lo = N3.frac (796091174523) (1099511627776) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (796091174523 : Int) * 1099511627776 = (796091174523 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082F00AtanValue.lo = q11EdgeS005G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082F00.a.hi = N3.frac (796091174525) (1099511627776) := by simp only [q11EdgeS005G027082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (796091174525 : Int) * 1099511627776 = (796091174525 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082F00AtanValue.hi = q11EdgeS005G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082F00_exact : edge (q11EdgeS005G027082X + frequencyEdge 0) q11EdgeS005G027082Y = q11EdgeS005G027082F00 := by
  rw [q11EdgeS005G027082F00U_exact]
  exact q11EdgeS005G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
