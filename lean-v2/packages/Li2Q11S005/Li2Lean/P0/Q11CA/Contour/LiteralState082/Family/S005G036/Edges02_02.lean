/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G036.Coordinates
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

def q11EdgeS005G036082P02U : Rat := ((-428858221554907770390571 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082P02LogArgument : Rat := ((201598258852698309309502544608216665425885706041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082P02AtanArgument : Rat := ((-428858221554907770390571 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082P02U_exact : q11EdgeS005G036082X - pinnedEdge 2 = q11EdgeS005G036082P02U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (16 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-428858221554907770390571 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 2) = N3.frac (-428858221554907770390571) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P02U = N3.frac (-428858221554907770390571) (679239036534770486605000) := by simp only [q11EdgeS005G036082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-428858221554907770390571 : Int) * 679239036534770486605000 = (-428858221554907770390571 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 2) = q11EdgeS005G036082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P02LogArgument_exact : q11EdgeS005G036082P02U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P02LogArgument := by
  have hBridge1 : q11EdgeS005G036082P02U = N3.frac (-428858221554907770390571) (679239036534770486605000) := by simp only [q11EdgeS005G036082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-428858221554907770390571 : Int) * (-428858221554907770390571 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (183919374195238359765476142108216665425885706041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02U * q11EdgeS005G036082P02U) = N3.frac (183919374195238359765476142108216665425885706041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02U ^ 2) = (q11EdgeS005G036082P02U * q11EdgeS005G036082P02U) := pow_two q11EdgeS005G036082P02U
  have hBridge8 : (q11EdgeS005G036082P02U ^ 2) = N3.frac (183919374195238359765476142108216665425885706041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * (26592393391690000000 : Int) * (18454626750107331035665667956149939377041 : Int) = (707155386298397981761056100000000000000 : Int) * 135847807306954097321 * 135847807306954097321 := by decide +kernel
  have hBridge14 : (q11EdgeS005G036082Y * q11EdgeS005G036082Y) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G036082Y ^ 2) = (q11EdgeS005G036082Y * q11EdgeS005G036082Y) := pow_two q11EdgeS005G036082Y
  have hBridge16 : (q11EdgeS005G036082Y ^ 2) = N3.frac (707155386298397981761056100000000000000) (18454626750107331035665667956149939377041) := hBridge15.trans hBridge14
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18454626750107331035665667956149939377041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((183919374195238359765476142108216665425885706041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P02U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P02LogArgument = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 = (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P02U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P02AtanArgument_exact : q11EdgeS005G036082P02U / q11EdgeS005G036082Y = q11EdgeS005G036082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P02U = N3.frac (-428858221554907770390571) (679239036534770486605000) := by simp only [q11EdgeS005G036082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-428858221554907770390571 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-428858221554907770390571 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02U / q11EdgeS005G036082Y) = N3.frac (-428858221554907770390571) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P02AtanArgument = N3.frac (-428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-428858221554907770390571 : Int) * 132961966958450000000000 = (-428858221554907770390571 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P02U / q11EdgeS005G036082Y) = q11EdgeS005G036082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P02LogK : Int := -1
def q11EdgeS005G036082P02LogDown : Rat := ((960884802491 : Rat) / 1099511627776)
def q11EdgeS005G036082P02LogUp : Rat := ((240221200623 : Rat) / 274877906944)
def q11EdgeS005G036082P02LogY : Rat := ((-138626825285 : Rat) / 2060396430267)
theorem q11EdgeS005G036082P02LogK_exact : logRed q11EdgeS005G036082P02LogArgument = q11EdgeS005G036082P02LogK := by
  have hBridge1 : q11EdgeS005G036082P02LogArgument = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (131486470864850298605546274105969445832790071561 : Int) * 201598258852698309309502544608216665425885706041 + (-57454304436443179287218305366221169163331995016 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P02LogArgument.num = (201598258852698309309502544608216665425885706041 : Int) ∧ q11EdgeS005G036082P02LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (131486470864850298605546274105969445832790071561) (-57454304436443179287218305366221169163331995016) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 157 ≤ 201598258852698309309502544608216665425885706041 := by decide +kernel
  have hInt6 : (201598258852698309309502544608216665425885706041 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 201598258852698309309502544608216665425885706041 = 157 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (230682834376341637945820849451874242213012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (201598258852698309309502544608216665425885706041 : Int) * 2 * (230682834376341637945820849451874242213012500000 : Int) = (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P02LogArgument / pow2z (-1 : Int)) = N3.frac (201598258852698309309502544608216665425885706041) (230682834376341637945820849451874242213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (230682834376341637945820849451874242213012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (201598258852698309309502544608216665425885706041 : Int) * 3 ≤ (4 : Int) * 230682834376341637945820849451874242213012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (230682834376341637945820849451874242213012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 230682834376341637945820849451874242213012500000 ≤ (201598258852698309309502544608216665425885706041 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (157 : Int) - 158 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 201598258852698309309502544608216665425885706041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G036082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G036082P02LogDown_exact : rdn (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK) = q11EdgeS005G036082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G036082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G036082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082P02LogArgument = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230682834376341637945820849451874242213012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (201598258852698309309502544608216665425885706041 : Int) * 2 * (230682834376341637945820849451874242213012500000 : Int) = (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK) = N3.frac (201598258852698309309502544608216665425885706041) (230682834376341637945820849451874242213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (230682834376341637945820849451874242213012500000 : Nat) := by decide +kernel
  have hInt18 : (960884802491 : Int) * 230682834376341637945820849451874242213012500000 ≤ (201598258852698309309502544608216665425885706041 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (201598258852698309309502544608216665425885706041 : Int) * 1099511627776 < ((960884802491 : Int)+1) * 230682834376341637945820849451874242213012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK)) = N3.frac (960884802491) 1099511627776 := root129_rdn_cert (960884802491 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P02LogDown = N3.frac (960884802491) (1099511627776) := by simp only [q11EdgeS005G036082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (960884802491 : Int) * 1099511627776 = (960884802491 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK)) = q11EdgeS005G036082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082P02LogUp_exact : rup (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK) = q11EdgeS005G036082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G036082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G036082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G036082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082P02LogArgument = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (230682834376341637945820849451874242213012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (201598258852698309309502544608216665425885706041 : Int) * 2 * (230682834376341637945820849451874242213012500000 : Int) = (201598258852698309309502544608216665425885706041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK) = N3.frac (201598258852698309309502544608216665425885706041) (230682834376341637945820849451874242213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (230682834376341637945820849451874242213012500000 : Nat) := by decide +kernel
  have hInt25 : ((960884802492 : Int)-1) * 230682834376341637945820849451874242213012500000 < (201598258852698309309502544608216665425885706041 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (201598258852698309309502544608216665425885706041 : Int) * 1099511627776 ≤ (960884802492 : Int) * 230682834376341637945820849451874242213012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK)) = N3.frac (960884802492) 1099511627776 := root129_rup_cert (960884802492 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082P02LogUp = N3.frac (240221200623) (274877906944) := by simp only [q11EdgeS005G036082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (960884802492 : Int) * 274877906944 = (240221200623 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082P02LogArgument / pow2z q11EdgeS005G036082P02LogK)) = q11EdgeS005G036082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082P02LogY_exact : logCoordinate q11EdgeS005G036082P02LogDown = q11EdgeS005G036082P02LogY := by
  have hBridge1 : q11EdgeS005G036082P02LogDown = N3.frac (960884802491) (1099511627776) := by simp only [q11EdgeS005G036082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((960884802491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138626825285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P02LogDown - (1 : Rat)) = N3.frac (-138626825285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((960884802491 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2060396430267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P02LogDown + (1 : Rat)) = N3.frac (2060396430267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-138626825285 : Int) * 1099511627776 * (2060396430267 : Int) = (-138626825285 : Int) * 1099511627776 * (2060396430267 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P02LogDown - (1 : Rat)) / (q11EdgeS005G036082P02LogDown + (1 : Rat))) = N3.frac (-138626825285) (2060396430267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P02LogDown = ((q11EdgeS005G036082P02LogDown - (1 : Rat)) / (q11EdgeS005G036082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P02LogDown = N3.frac (-138626825285) (2060396430267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-138626825285 : Int) * 2060396430267 = (-138626825285 : Int) * 2060396430267 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P02LogDown = q11EdgeS005G036082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P02LogH0 : Rat := ((5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588 : Rat) / 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313)
def q11EdgeS005G036082P02LogH1 : Rat := ((398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899 : Rat) / 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617)
def q11EdgeS005G036082P02LogH2 : Rat := ((281438242289531360098104268992321855403539453068278196089369595844933276128 : Rat) / 1402639830823611800175905954234543993668695425462955325103168974724234793765)
def q11EdgeS005G036082P02LogH3 : Rat := ((9473459278166287600258558175290039459742983455211 : Rat) / 66080692493877368311286656172516645711793659765577)
def q11EdgeS005G036082P02LogH4 : Rat := ((1735945352541642361799452 : Rat) / 15565855982808987510201393)
def q11EdgeS005G036082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P02LogP1 : Rat := ((19217396688597915331225 : Rat) / 4245233449856996593691289)
def q11EdgeS005G036082P02LogP2 : Rat := ((369308335486934121556332978708913901460000625 : Rat) / 18022007043784736812169088047049994285034634481521)
def q11EdgeS005G036082P02LogP3 : Rat := ((7097144783458215770607686427415965771455705503604393284785582015625 : Rat) / 76507627135833370918685779321884217836474295934343017732900125894049170569)
def q11EdgeS005G036082P02LogP4 : Rat := ((136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625 : Rat) / 324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441)
def q11EdgeS005G036082P02LogP5 : Rat := ((2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625 : Rat) / 1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449)
def q11EdgeS005G036082P02LogP6 : Rat := ((50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625 : Rat) / 5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761)
theorem q11EdgeS005G036082P02LogH6_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 6 0 = q11EdgeS005G036082P02LogH6 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P02LogH5_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 5 1 = q11EdgeS005G036082P02LogH5 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4245233449856996593691289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH6)) = q11EdgeS005G036082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 5 0 q11EdgeS005G036082P02LogH6 q11EdgeS005G036082P02LogH5 q11EdgeS005G036082P02LogH6_exact hBridge32
theorem q11EdgeS005G036082P02LogH4_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 4 2 = q11EdgeS005G036082P02LogH4 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH4 = N3.frac (1735945352541642361799452) (15565855982808987510201393) := by simp only [q11EdgeS005G036082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46697567948426962530604179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (1 : Int) * (46697567948426962530604179 : Int) = (19217396688597915331225 : Int) * 4245233449856996593691289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH5) = N3.frac (19217396688597915331225) (46697567948426962530604179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46697567948426962530604179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15565855982808987510201393 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46697567948426962530604179 + (19217396688597915331225 : Int) * 9) * (15565855982808987510201393 : Int) = (1735945352541642361799452 : Int) * 9 * 46697567948426962530604179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH5)) = N3.frac (1735945352541642361799452) (15565855982808987510201393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15565855982808987510201393 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15565855982808987510201393 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1735945352541642361799452 : Int) * 15565855982808987510201393 = (1735945352541642361799452 : Int) * 15565855982808987510201393 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH5)) = q11EdgeS005G036082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 4 1 q11EdgeS005G036082P02LogH5 q11EdgeS005G036082P02LogH4 q11EdgeS005G036082P02LogH5_exact hBridge32
theorem q11EdgeS005G036082P02LogH3_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 3 3 = q11EdgeS005G036082P02LogH3 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH3 = N3.frac (9473459278166287600258558175290039459742983455211) (66080692493877368311286656172516645711793659765577) := by simp only [q11EdgeS005G036082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH4 = N3.frac (1735945352541642361799452) (15565855982808987510201393) := by simp only [q11EdgeS005G036082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15565855982808987510201393 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (1735945352541642361799452 : Int) * (66080692493877368311286656172516645711793659765577 : Int) = (33360350469520698646178722073375786629603488700 : Int) * 4245233449856996593691289 * 15565855982808987510201393 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH4) = N3.frac (33360350469520698646178722073375786629603488700) (66080692493877368311286656172516645711793659765577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66080692493877368311286656172516645711793659765577 + (33360350469520698646178722073375786629603488700 : Int) * 7) * (66080692493877368311286656172516645711793659765577 : Int) = (9473459278166287600258558175290039459742983455211 : Int) * 7 * 66080692493877368311286656172516645711793659765577 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH4)) = N3.frac (9473459278166287600258558175290039459742983455211) (66080692493877368311286656172516645711793659765577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9473459278166287600258558175290039459742983455211 : Int) * 66080692493877368311286656172516645711793659765577 = (9473459278166287600258558175290039459742983455211 : Int) * 66080692493877368311286656172516645711793659765577 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH4)) = q11EdgeS005G036082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 3 2 q11EdgeS005G036082P02LogH4 q11EdgeS005G036082P02LogH3 q11EdgeS005G036082P02LogH4_exact hBridge32
theorem q11EdgeS005G036082P02LogH2_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 2 4 = q11EdgeS005G036082P02LogH2 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH2 = N3.frac (281438242289531360098104268992321855403539453068278196089369595844933276128) (1402639830823611800175905954234543993668695425462955325103168974724234793765) := by simp only [q11EdgeS005G036082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH3 = N3.frac (9473459278166287600258558175290039459742983455211) (66080692493877368311286656172516645711793659765577) := by simp only [q11EdgeS005G036082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66080692493877368311286656172516645711793659765577 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (280527966164722360035181190846908798733739085092591065020633794944846958753 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (9473459278166287600258558175290039459742983455211 : Int) * (280527966164722360035181190846908798733739085092591065020633794944846958753 : Int) = (182055224961800012584615629082611333960073595137426213747160180017263475 : Int) * 4245233449856996593691289 * 66080692493877368311286656172516645711793659765577 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH3) = N3.frac (182055224961800012584615629082611333960073595137426213747160180017263475) (280527966164722360035181190846908798733739085092591065020633794944846958753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280527966164722360035181190846908798733739085092591065020633794944846958753 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1402639830823611800175905954234543993668695425462955325103168974724234793765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 280527966164722360035181190846908798733739085092591065020633794944846958753 + (182055224961800012584615629082611333960073595137426213747160180017263475 : Int) * 5) * (1402639830823611800175905954234543993668695425462955325103168974724234793765 : Int) = (281438242289531360098104268992321855403539453068278196089369595844933276128 : Int) * 5 * 280527966164722360035181190846908798733739085092591065020633794944846958753 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH3)) = N3.frac (281438242289531360098104268992321855403539453068278196089369595844933276128) (1402639830823611800175905954234543993668695425462955325103168974724234793765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1402639830823611800175905954234543993668695425462955325103168974724234793765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1402639830823611800175905954234543993668695425462955325103168974724234793765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (281438242289531360098104268992321855403539453068278196089369595844933276128 : Int) * 1402639830823611800175905954234543993668695425462955325103168974724234793765 = (281438242289531360098104268992321855403539453068278196089369595844933276128 : Int) * 1402639830823611800175905954234543993668695425462955325103168974724234793765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH3)) = q11EdgeS005G036082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 2 3 q11EdgeS005G036082P02LogH3 q11EdgeS005G036082P02LogH2 q11EdgeS005G036082P02LogH3_exact hBridge32
theorem q11EdgeS005G036082P02LogH1_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 1 5 = q11EdgeS005G036082P02LogH1 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH1 = N3.frac (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899) (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617) := by simp only [q11EdgeS005G036082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH2 = N3.frac (281438242289531360098104268992321855403539453068278196089369595844933276128) (1402639830823611800175905954234543993668695425462955325103168974724234793765) := by simp only [q11EdgeS005G036082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1402639830823611800175905954234543993668695425462955325103168974724234793765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (281438242289531360098104268992321855403539453068278196089369595844933276128 : Int) * (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) = (1081702069083931547295874255906957976790224921605414938301828144670708044768856865519619501099360 : Int) * 4245233449856996593691289 * 1402639830823611800175905954234543993668695425462955325103168974724234793765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH2) = N3.frac (1081702069083931547295874255906957976790224921605414938301828144670708044768856865519619501099360) (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 + (1081702069083931547295874255906957976790224921605414938301828144670708044768856865519619501099360 : Int) * 3) * (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) = (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899 : Int) * 3 * 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH2)) = N3.frac (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899) (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899 : Int) * 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 = (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899 : Int) * 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH2)) = q11EdgeS005G036082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 1 4 q11EdgeS005G036082P02LogH2 q11EdgeS005G036082P02LogH1 q11EdgeS005G036082P02LogH2_exact hBridge32
theorem q11EdgeS005G036082P02LogH0_exact : hsum (q11EdgeS005G036082P02LogY ^ 2) 0 6 = q11EdgeS005G036082P02LogH0 := by
  have hBridge1 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge8 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P02LogH0 = N3.frac (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588) (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313) := by simp only [q11EdgeS005G036082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P02LogH1 = N3.frac (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899) (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617) := by simp only [q11EdgeS005G036082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19217396688597915331225 : Int) * (398050603930027637566590622489928380269030892991482314254056445524393455111302960574973232100566899 : Int) * (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) = (7649496357859313464613796769728840253379323293659279999149239205816474905890394067448182045171597844281949771925856121275 : Int) * 4245233449856996593691289 * 1190906705582831118057884244702064266876722004209630697947263852139168241199602311128360837798402617 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH1) = N3.frac (7649496357859313464613796769728840253379323293659279999149239205816474905890394067448182045171597844281949771925856121275) (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 + (7649496357859313464613796769728840253379323293659279999149239205816474905890394067448182045171597844281949771925856121275 : Int) * 1) * (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) = (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588 : Int) * 1 * 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH1)) = N3.frac (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588) (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588 : Int) * 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 = (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588 : Int) * 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P02LogY ^ 2) * q11EdgeS005G036082P02LogH1)) = q11EdgeS005G036082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 0 5 q11EdgeS005G036082P02LogH1 q11EdgeS005G036082P02LogH0 q11EdgeS005G036082P02LogH1_exact hBridge32
theorem q11EdgeS005G036082P02LogP0_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P02LogP0 := by
  have hBridge1 : q11EdgeS005G036082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P02LogP1_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P02LogP1 := by
  have hBridge1 : q11EdgeS005G036082P02LogP1 = N3.frac (19217396688597915331225) (4245233449856996593691289) := by simp only [q11EdgeS005G036082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19217396688597915331225 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 1 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP0 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19217396688597915331225 : Int) * 4245233449856996593691289 = (19217396688597915331225 : Int) * 4245233449856996593691289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP0 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 0 q11EdgeS005G036082P02LogP0 q11EdgeS005G036082P02LogP1 q11EdgeS005G036082P02LogP0_exact hBridge19
theorem q11EdgeS005G036082P02LogP2_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P02LogP2 := by
  have hBridge1 : q11EdgeS005G036082P02LogP2 = N3.frac (369308335486934121556332978708913901460000625) (18022007043784736812169088047049994285034634481521) := by simp only [q11EdgeS005G036082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP1 = N3.frac (19217396688597915331225) (4245233449856996593691289) := by simp only [q11EdgeS005G036082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18022007043784736812169088047049994285034634481521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19217396688597915331225 : Int) * (19217396688597915331225 : Int) * (18022007043784736812169088047049994285034634481521 : Int) = (369308335486934121556332978708913901460000625 : Int) * 4245233449856996593691289 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP1 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (369308335486934121556332978708913901460000625) (18022007043784736812169088047049994285034634481521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18022007043784736812169088047049994285034634481521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18022007043784736812169088047049994285034634481521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (369308335486934121556332978708913901460000625 : Int) * 18022007043784736812169088047049994285034634481521 = (369308335486934121556332978708913901460000625 : Int) * 18022007043784736812169088047049994285034634481521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP1 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 1 q11EdgeS005G036082P02LogP1 q11EdgeS005G036082P02LogP2 q11EdgeS005G036082P02LogP1_exact hBridge19
theorem q11EdgeS005G036082P02LogP3_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P02LogP3 := by
  have hBridge1 : q11EdgeS005G036082P02LogP3 = N3.frac (7097144783458215770607686427415965771455705503604393284785582015625) (76507627135833370918685779321884217836474295934343017732900125894049170569) := by simp only [q11EdgeS005G036082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP2 = N3.frac (369308335486934121556332978708913901460000625) (18022007043784736812169088047049994285034634481521) := by simp only [q11EdgeS005G036082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (18022007043784736812169088047049994285034634481521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76507627135833370918685779321884217836474295934343017732900125894049170569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (369308335486934121556332978708913901460000625 : Int) * (19217396688597915331225 : Int) * (76507627135833370918685779321884217836474295934343017732900125894049170569 : Int) = (7097144783458215770607686427415965771455705503604393284785582015625 : Int) * 18022007043784736812169088047049994285034634481521 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP2 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (7097144783458215770607686427415965771455705503604393284785582015625) (76507627135833370918685779321884217836474295934343017732900125894049170569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76507627135833370918685779321884217836474295934343017732900125894049170569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76507627135833370918685779321884217836474295934343017732900125894049170569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7097144783458215770607686427415965771455705503604393284785582015625 : Int) * 76507627135833370918685779321884217836474295934343017732900125894049170569 = (7097144783458215770607686427415965771455705503604393284785582015625 : Int) * 76507627135833370918685779321884217836474295934343017732900125894049170569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP2 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 2 q11EdgeS005G036082P02LogP2 q11EdgeS005G036082P02LogP3 q11EdgeS005G036082P02LogP2_exact hBridge19
theorem q11EdgeS005G036082P02LogP4_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P02LogP4 := by
  have hBridge1 : q11EdgeS005G036082P02LogP4 = N3.frac (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625) (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441) := by simp only [q11EdgeS005G036082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP3 = N3.frac (7097144783458215770607686427415965771455705503604393284785582015625) (76507627135833370918685779321884217836474295934343017732900125894049170569) := by simp only [q11EdgeS005G036082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (76507627135833370918685779321884217836474295934343017732900125894049170569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7097144783458215770607686427415965771455705503604393284785582015625 : Int) * (19217396688597915331225 : Int) * (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 : Int) = (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625 : Int) * 76507627135833370918685779321884217836474295934343017732900125894049170569 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP3 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625) (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625 : Int) * 324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 = (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625 : Int) * 324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP3 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 3 q11EdgeS005G036082P02LogP3 q11EdgeS005G036082P02LogP4 q11EdgeS005G036082P02LogP3_exact hBridge19
theorem q11EdgeS005G036082P02LogP5_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P02LogP5 := by
  have hBridge1 : q11EdgeS005G036082P02LogP5 = N3.frac (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625) (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449) := by simp only [q11EdgeS005G036082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP4 = N3.frac (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625) (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441) := by simp only [q11EdgeS005G036082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (136388646660129884610418720880996546464473593978763640379891560859461976273976825000390625 : Int) * (19217396688597915331225 : Int) * (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 : Int) = (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625 : Int) * 324792737886226668561241157646017527330015092057172008531071959674318611236255175762280228490473441 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP4 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625) (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625 : Int) * 1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 = (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625 : Int) * 1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP4 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 4 q11EdgeS005G036082P02LogP4 q11EdgeS005G036082P02LogP5 q11EdgeS005G036082P02LogP4_exact hBridge19
theorem q11EdgeS005G036082P02LogP6_exact : (q11EdgeS005G036082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P02LogP6 := by
  have hBridge1 : q11EdgeS005G036082P02LogP6 = N3.frac (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625) (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761) := by simp only [q11EdgeS005G036082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P02LogP5 = N3.frac (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625) (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449) := by simp only [q11EdgeS005G036082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge10 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge9.trans hBridge8
  have hInt11 : (1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2621034726688731169005203946910019013747314828478335956610429771113504663750324270570410340249332421301259765625 : Int) * (19217396688597915331225 : Int) * (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 : Int) = (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625 : Int) * 1378820995145245279796181590957711340098696490043985961944636614534602499387538357002668340648910567504456217766937407555449 * 4245233449856996593691289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P02LogP5 * (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625) (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625 : Int) * 5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 = (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625 : Int) * 5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P02LogP5 * (q11EdgeS005G036082P02LogY ^ 2)) = q11EdgeS005G036082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02LogY ^ 2) 5 q11EdgeS005G036082P02LogP5 q11EdgeS005G036082P02LogP6 q11EdgeS005G036082P02LogP5_exact hBridge19
def q11EdgeS005G036082P02LogPositive : QI := ⟨((-455150555111 : Rat) / 549755813888), ((-227575277555 : Rat) / 274877906944)⟩
theorem q11EdgeS005G036082P02LogPositive_exact : logPos q11EdgeS005G036082P02LogArgument q11EdgeS005G036082P02LogK = q11EdgeS005G036082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P02LogArgument q11EdgeS005G036082P02LogK q11EdgeS005G036082P02LogDown q11EdgeS005G036082P02LogUp q11EdgeS005G036082P02LogY q11EdgeS005G036082P02LogH0 q11EdgeS005G036082P02LogP6 q11EdgeS005G036082P02LogPositive
    q11EdgeS005G036082P02LogDown_exact q11EdgeS005G036082P02LogUp_exact q11EdgeS005G036082P02LogY_exact q11EdgeS005G036082P02LogH0_exact q11EdgeS005G036082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02LogDown = N3.frac (960884802491) (1099511627776) := by simp only [q11EdgeS005G036082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P02LogUp = N3.frac (240221200623) (274877906944) := by simp only [q11EdgeS005G036082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P02LogY = N3.frac (-138626825285) (2060396430267) := by simp only [q11EdgeS005G036082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P02LogH0 = N3.frac (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588) (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313) := by simp only [q11EdgeS005G036082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P02LogP6 = N3.frac (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625) (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761) := by simp only [q11EdgeS005G036082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (960884802491 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2060396430267 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-138626825285 : Int) * 1 < (0 : Int) * 2060396430267 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082P02LogY) = N3.frac (138626825285) (2060396430267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138626825285) (2060396430267))
  have hInt18 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-138626825285 : Int) * (5063326478557092006050612963614670420615266453454941140462816825832692305993531036410565431091177012027288081584029683824588 : Int) * (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) = (-701912875103848292420448486174166978461490004846819710098897552153666910944128985324712427543937302551315208538112109025804951263107580 : Int) * 2060396430267 * 5055676982199232692585999166844941580361887130161281860463667586626875831087640642343117249046005414183006131812103827703313 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0) = N3.frac (-701912875103848292420448486174166978461490004846819710098897552153666910944128985324712427543937302551315208538112109025804951263107580) (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-701912875103848292420448486174166978461490004846819710098897552153666910944128985324712427543937302551315208538112109025804951263107580 : Int) * (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) = (-1403825750207696584840896972348333956922980009693639420197795104307333821888257970649424855087874605102630417076224218051609902526215160 : Int) * 1 * 10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) = N3.frac (-1403825750207696584840896972348333956922980009693639420197795104307333821888257970649424855087874605102630417076224218051609902526215160) (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12060359512176875031267722595755167213308568923819460061413293381002618248946282287441699603881685048071358114574091502090372765439236045294051948932216867494187 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138626825285 : Int) * (50369464077368164420923294628503855200470055787568635066440563095886814942112967374282676930447737385600194613917005228273437744140625 : Int) * (12060359512176875031267722595755167213308568923819460061413293381002618248946282287441699603881685048071358114574091502090372765439236045294051948932216867494187 : Int) = (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 2060396430267 * 5853417009955706771249622524259332947558702102207237177228054629604812343244934370127646807783297969698587352272090997087256877656761645116855783761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) = N3.frac (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125) (12060359512176875031267722595755167213308568923819460061413293381002618248946282287441699603881685048071358114574091502090372765439236045294051948932216867494187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2060396430267 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-138626825285 : Int) * (-138626825285 : Int) * (4245233449856996593691289 : Int) = (19217396688597915331225 : Int) * 2060396430267 * 2060396430267 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) = N3.frac (19217396688597915331225) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082P02LogY ^ 2) = (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogY) := pow_two q11EdgeS005G036082P02LogY
  have hBridge39 : (q11EdgeS005G036082P02LogY ^ 2) = N3.frac (19217396688597915331225) (4245233449856996593691289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4245233449856996593691289 - (19217396688597915331225 : Int) * 1) * (4245233449856996593691289 : Int) = (4226016053168398678360064 : Int) * 1 * 4245233449856996593691289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2)) = N3.frac (4226016053168398678360064) (4245233449856996593691289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12060359512176875031267722595755167213308568923819460061413293381002618248946282287441699603881685048071358114574091502090372765439236045294051948932216867494187 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4245233449856996593691289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12005764466771205874201912828205195778897565675219415046403413359480533264534441413614145866606771436490888434201260450828620316991417129004075050164585351872512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4226016053168398678360064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 4245233449856996593691289 * (12005764466771205874201912828205195778897565675219415046403413359480533264534441413614145866606771436490888434201260450828620316991417129004075050164585351872512 : Int) = (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 12060359512176875031267722595755167213308568923819460061413293381002618248946282287441699603881685048071358114574091502090372765439236045294051948932216867494187 * (4226016053168398678360064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))) = N3.frac (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125) (12005764466771205874201912828205195778897565675219415046403413359480533264534441413614145866606771436490888434201260450828620316991417129004075050164585351872512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12005764466771205874201912828205195778897565675219415046403413359480533264534441413614145866606771436490888434201260450828620316991417129004075050164585351872512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * (6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 : Int) = (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 1 * 12005764466771205874201912828205195778897565675219415046403413359480533264534441413614145866606771436490888434201260450828620316991417129004075050164585351872512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2)))) = N3.frac (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125) (6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G036082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G036082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G036082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G036082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((240221200623 : Int) * 1099511627776 - (960884802491 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (960884802491 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (960884802491 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (960884802491 : Int) = (1 : Int) * 1099511627776 * (960884802491 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) / q11EdgeS005G036082P02LogDown) = N3.frac (1) (960884802491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1403825750207696584840896972348333956922980009693639420197795104307333821888257970649424855087874605102630417076224218051609902526215160 : Int) * 6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 - (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571) * (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) = (-8898885234343421187158422628350163350399399464307151721113578637664623247989298896598655605703770911212136467226897701494450859100584412773792758222634225789735 : Int) * 10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 * 6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) = N3.frac (-8898885234343421187158422628350163350399399464307151721113578637664623247989298896598655605703770911212136467226897701494450859100584412773792758222634225789735) (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8898885234343421187158422628350163350399399464307151721113578637664623247989298896598655605703770911212136467226897701494450859100584412773792758222634225789735 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) * (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Int) = (-26068007985446082232200718245032263674154782714795943561994321226597463775432530247513993276626994130120902950779450044868498420577230959228269581778056701878769950618010881619 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogK : Rat) * L2.hi)) = N3.frac (-26068007985446082232200718245032263674154782714795943561994321226597463775432530247513993276626994130120902950779450044868498420577230959228269581778056701878769950618010881619) (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1403825750207696584840896972348333956922980009693639420197795104307333821888257970649424855087874605102630417076224218051609902526215160 : Int) * 6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 + (6982558896352400251800486762852182915824501073537480248301380307130520197115421716927589857039278587377160853605470713270293396363306954345703125 : Int) * 10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571) * (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) = (-8898885234343267570862702875544623739690616716283003582089960813099160617622542025154319066425998504235281603097975403955671538744892466319072765469638620320985 : Int) * 10416698806706338342790675280270753773283789753003874333276161096936529950055633643507065666511422766638620646240630794583072926369374571 * 6002882233385602937100956414102597889448782837609707523201706679740266632267220706807072933303385718245444217100630225414310158495708564502037525082292675936256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) = N3.frac (-8898885234343267570862702875544623739690616716283003582089960813099160617622542025154319066425998504235281603097975403955671538744892466319072765469638620320985) (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (960884802491 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8898885234343267570862702875544623739690616716283003582089960813099160617622542025154319066425998504235281603097975403955671538744892466319072765469638620320985 : Int) * 960884802491 + (1 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) * (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) = (-8898885234274547882096618858405633473779548267287385059697244179976270505958767486520263192051209123449221822193308192907499156625246065539901724499266990216409 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 * 960884802491 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) / q11EdgeS005G036082P02LogDown)) = N3.frac (-8898885234274547882096618858405633473779548267287385059697244179976270505958767486520263192051209123449221822193308192907499156625246065539901724499266990216409) (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8898885234274547882096618858405633473779548267287385059697244179976270505958767486520263192051209123449221822193308192907499156625246065539901724499266990216409 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816) * (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Int) = (-26068007985413240881107504460570397529531998234903739640580770340013153470416131730117287960747410191742667874208974108223156743453472032973306448220346040094193337775496262061 : Int) * 66031704567241632308110520555128576783936611213706782755218773477142932954939427774877802266337242900699886388106932479557411743452794209522412775905219435298816 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) / q11EdgeS005G036082P02LogDown)) + ((q11EdgeS005G036082P02LogK : Rat) * L2.lo)) = N3.frac (-26068007985413240881107504460570397529531998234903739640580770340013153470416131730117287960747410191742667874208974108223156743453472032973306448220346040094193337775496262061) (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-910301110222 : Int) * 31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 ≤ (-26068007985446082232200718245032263674154782714795943561994321226597463775432530247513993276626994130120902950779450044868498420577230959228269581778056701878769950618010881619 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-26068007985446082232200718245032263674154782714795943561994321226597463775432530247513993276626994130120902950779450044868498420577230959228269581778056701878769950618010881619 : Int) * 1099511627776 < ((-910301110222 : Int)+1) * 31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogK : Rat) * L2.hi))) = N3.frac (-910301110222) 1099511627776 := root129_rdn_cert (-910301110222 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-910301110220 : Int)-1) * 31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 < (-26068007985413240881107504460570397529531998234903739640580770340013153470416131730117287960747410191742667874208974108223156743453472032973306448220346040094193337775496262061 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-26068007985413240881107504460570397529531998234903739640580770340013153470416131730117287960747410191742667874208974108223156743453472032973306448220346040094193337775496262061 : Int) * 1099511627776 ≤ (-910301110220 : Int) * 31486370357151809839301357533993042365997605902531997087106119860240427472562517058791066296738263559675162500432459106234269973493954758416372669174775808000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) / q11EdgeS005G036082P02LogDown)) + ((q11EdgeS005G036082P02LogK : Rat) * L2.lo))) = N3.frac (-910301110220) 1099511627776 := root129_rup_cert (-910301110220 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082P02LogPositive.lo = N3.frac (-455150555111) (549755813888) := by simp only [q11EdgeS005G036082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082P02LogPositive.hi = N3.frac (-227575277555) (274877906944) := by simp only [q11EdgeS005G036082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-910301110222 : Int) * 549755813888 = (-455150555111 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogK : Rat) * L2.hi))) = q11EdgeS005G036082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-910301110220 : Int) * 274877906944 = (-227575277555 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082P02LogY * q11EdgeS005G036082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P02LogY) * q11EdgeS005G036082P02LogP6) / ((1 : Rat) - (q11EdgeS005G036082P02LogY ^ 2))))) + ((q11EdgeS005G036082P02LogUp - q11EdgeS005G036082P02LogDown) / q11EdgeS005G036082P02LogDown)) + ((q11EdgeS005G036082P02LogK : Rat) * L2.lo))) = q11EdgeS005G036082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082P02LogValue : QI := ⟨((-455150555111 : Rat) / 549755813888), ((-227575277555 : Rat) / 274877906944)⟩
theorem q11EdgeS005G036082P02LogValue_exact : logI q11EdgeS005G036082P02LogArgument = q11EdgeS005G036082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P02LogArgument q11EdgeS005G036082P02LogK q11EdgeS005G036082P02LogPositive q11EdgeS005G036082P02LogValue q11EdgeS005G036082P02LogK_exact q11EdgeS005G036082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02LogArgument = N3.frac (201598258852698309309502544608216665425885706041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (201598258852698309309502544608216665425885706041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P02LogPositive.lo = N3.frac (-455150555111) (549755813888) := by simp only [q11EdgeS005G036082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P02LogPositive.hi = N3.frac (-227575277555) (274877906944) := by simp only [q11EdgeS005G036082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P02LogValue.lo = N3.frac (-455150555111) (549755813888) := by simp only [q11EdgeS005G036082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P02LogValue.hi = N3.frac (-227575277555) (274877906944) := by simp only [q11EdgeS005G036082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-455150555111 : Int) * 549755813888 = (-455150555111 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P02LogPositive.lo = q11EdgeS005G036082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-227575277555 : Int) * 274877906944 = (-227575277555 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P02LogPositive.hi = q11EdgeS005G036082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P02AtanMagnitude : Rat := ((428858221554907770390571 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082P02AtanReduced : Rat := ((132961966958450000000000 : Rat) / 428858221554907770390571)
def q11EdgeS005G036082P02AtanRatio : Rat := ((102989646278892229609429 : Rat) / 1848394853178081081562284)
def q11EdgeS005G036082P02AtanDown : Rat := ((61263053957 : Rat) / 1099511627776)
def q11EdgeS005G036082P02AtanUp : Rat := ((30631526979 : Rat) / 549755813888)
def q11EdgeS005G036082P02AtanIndex : Nat := 1
theorem q11EdgeS005G036082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P02AtanArgument = q11EdgeS005G036082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P02AtanArgument = N3.frac (-428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-428858221554907770390571 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P02AtanArgument) = N3.frac (428858221554907770390571) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-428858221554907770390571) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082P02AtanMagnitude = N3.frac (428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (428858221554907770390571 : Int) * 132961966958450000000000 = (428858221554907770390571 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P02AtanArgument) = q11EdgeS005G036082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P02AtanMagnitude = q11EdgeS005G036082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P02AtanMagnitude = N3.frac (428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (428858221554907770390571 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (428858221554907770390571 : Int) = (132961966958450000000000 : Int) * 1 * (428858221554907770390571 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P02AtanMagnitude) = N3.frac (132961966958450000000000) (428858221554907770390571) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P02AtanReduced = N3.frac (132961966958450000000000) (428858221554907770390571) := by simp only [q11EdgeS005G036082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 428858221554907770390571 = (132961966958450000000000 : Int) * 428858221554907770390571 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P02AtanMagnitude) = q11EdgeS005G036082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P02AtanIndex_exact : atIdx q11EdgeS005G036082P02AtanReduced = q11EdgeS005G036082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P02AtanReduced = N3.frac (132961966958450000000000) (428858221554907770390571) := by simp only [q11EdgeS005G036082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (428858221554907770390571 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 428858221554907770390571 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (428858221554907770390571 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (132961966958450000000000 : Int) * 8 < (3 : Int) * 428858221554907770390571 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P02AtanIndex]
theorem q11EdgeS005G036082P02AtanRatio_exact : (q11EdgeS005G036082P02AtanReduced - (q11EdgeS005G036082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P02AtanReduced * ((q11EdgeS005G036082P02AtanIndex : Rat) / 4)) = q11EdgeS005G036082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P02AtanReduced = N3.frac (132961966958450000000000) (428858221554907770390571) := by simp only [q11EdgeS005G036082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1715432886219631081562284 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 4 - (1 : Int) * 428858221554907770390571) * (1715432886219631081562284 : Int) = (102989646278892229609429 : Int) * 428858221554907770390571 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P02AtanReduced - ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (102989646278892229609429) (1715432886219631081562284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (1 : Int) * (428858221554907770390571 : Int) = (33240491739612500000000 : Int) * 428858221554907770390571 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P02AtanReduced * ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (33240491739612500000000) (428858221554907770390571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 428858221554907770390571 + (33240491739612500000000 : Int) * 1) * (428858221554907770390571 : Int) = (462098713294520270390571 : Int) * 1 * 428858221554907770390571 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P02AtanReduced * ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (462098713294520270390571) (428858221554907770390571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1715432886219631081562284 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (428858221554907770390571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1848394853178081081562284 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (462098713294520270390571 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (102989646278892229609429 : Int) * 428858221554907770390571 * (1848394853178081081562284 : Int) = (102989646278892229609429 : Int) * 1715432886219631081562284 * (462098713294520270390571 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P02AtanReduced - ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P02AtanReduced * ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (102989646278892229609429) (1848394853178081081562284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P02AtanRatio = N3.frac (102989646278892229609429) (1848394853178081081562284) := by simp only [q11EdgeS005G036082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1848394853178081081562284 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1848394853178081081562284 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (102989646278892229609429 : Int) * 1848394853178081081562284 = (102989646278892229609429 : Int) * 1848394853178081081562284 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P02AtanReduced - ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P02AtanReduced * ((q11EdgeS005G036082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P02AtanDown_exact : rdn q11EdgeS005G036082P02AtanRatio = q11EdgeS005G036082P02AtanDown := by
  have hBridge1 : q11EdgeS005G036082P02AtanRatio = N3.frac (102989646278892229609429) (1848394853178081081562284) := by simp only [q11EdgeS005G036082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1848394853178081081562284 : Nat) := by decide +kernel
  have hInt3 : (61263053957 : Int) * 1848394853178081081562284 ≤ (102989646278892229609429 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (102989646278892229609429 : Int) * 1099511627776 < ((61263053957 : Int)+1) * 1848394853178081081562284 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P02AtanRatio) = N3.frac (61263053957) 1099511627776 := root129_rdn_cert (61263053957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61263053957 : Int) * 1099511627776 = (61263053957 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P02AtanRatio) = q11EdgeS005G036082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P02AtanUp_exact : rup q11EdgeS005G036082P02AtanRatio = q11EdgeS005G036082P02AtanUp := by
  have hBridge1 : q11EdgeS005G036082P02AtanRatio = N3.frac (102989646278892229609429) (1848394853178081081562284) := by simp only [q11EdgeS005G036082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1848394853178081081562284 : Nat) := by decide +kernel
  have hInt3 : ((61263053958 : Int)-1) * 1848394853178081081562284 < (102989646278892229609429 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (102989646278892229609429 : Int) * 1099511627776 ≤ (61263053958 : Int) * 1848394853178081081562284 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P02AtanRatio) = N3.frac (61263053958) 1099511627776 := root129_rup_cert (61263053958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P02AtanUp = N3.frac (30631526979) (549755813888) := by simp only [q11EdgeS005G036082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61263053958 : Int) * 549755813888 = (30631526979 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P02AtanRatio) = q11EdgeS005G036082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P02AtanH0 : Rat := ((1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G036082P02AtanH1 : Rat := ((351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G036082P02AtanH2 : Rat := ((174530907956672828748403284756920030666152731142606107631843731288800164459 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G036082P02AtanH3 : Rat := ((144340177875877907029485376241522311181737350975439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082P02AtanH4 : Rat := ((13264405559739676281547295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P02AtanP1 : Rat := ((3753161780138293357849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082P02AtanP2 : Rat := ((14086223347890843090232584675265151569906801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082P02AtanP3 : Rat := ((52867875095795587024428835296686722067217840740282125370271831049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082P02AtanP4 : Rat := ((198421688206665111882089325237163923920683569739442341238205511536773391177663826053601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082P02AtanP5 : Rat := ((744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082P02AtanP6 : Rat := ((2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082P02AtanH6_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 6 0 = q11EdgeS005G036082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P02AtanH5_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 5 1 = q11EdgeS005G036082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3753161780138293357849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH6)) = q11EdgeS005G036082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 5 0 q11EdgeS005G036082P02AtanH6 q11EdgeS005G036082P02AtanH5 q11EdgeS005G036082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc491035211edb5c : q11EdgeS005G036082P02AtanH4 = N3.frac (13264405559739676281547295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanH4_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 4 2 = q11EdgeS005G036082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH4 = N3.frac (13264405559739676281547295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc491035211edb5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3753161780138293357849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3753161780138293357849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH5) = N3.frac (-3753161780138293357849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3753161780138293357849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264405559739676281547295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH5)) = N3.frac (13264405559739676281547295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264405559739676281547295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264405559739676281547295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH5)) = q11EdgeS005G036082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 4 1 q11EdgeS005G036082P02AtanH5 q11EdgeS005G036082P02AtanH4 q11EdgeS005G036082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccf4e1c89cc046c8 : q11EdgeS005G036082P02AtanH3 = N3.frac (144340177875877907029485376241522311181737350975439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanH3_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 3 3 = q11EdgeS005G036082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH3 = N3.frac (144340177875877907029485376241522311181737350975439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf4e1c89cc046c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH4 = N3.frac (13264405559739676281547295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bc491035211edb5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3753161780138293357849 : Int) * (13264405559739676281547295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49783459983068838954203171055672537742852968455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH4) = N3.frac (-49783459983068838954203171055672537742852968455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49783459983068838954203171055672537742852968455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144340177875877907029485376241522311181737350975439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH4)) = N3.frac (144340177875877907029485376241522311181737350975439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144340177875877907029485376241522311181737350975439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144340177875877907029485376241522311181737350975439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH4)) = q11EdgeS005G036082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 3 2 q11EdgeS005G036082P02AtanH4 q11EdgeS005G036082P02AtanH3 q11EdgeS005G036082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e4d456abb5c02d35 : q11EdgeS005G036082P02AtanH2 = N3.frac (174530907956672828748403284756920030666152731142606107631843731288800164459) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanH2_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 2 4 = q11EdgeS005G036082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH2 = N3.frac (174530907956672828748403284756920030666152731142606107631843731288800164459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4d456abb5c02d35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH3 = N3.frac (144340177875877907029485376241522311181737350975439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf4e1c89cc046c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3753161780138293357849 : Int) * (144340177875877907029485376241522311181737350975439 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-77390291277443976068633563325780480153634929616033844439056527833838673 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH3) = N3.frac (-77390291277443976068633563325780480153634929616033844439056527833838673) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-77390291277443976068633563325780480153634929616033844439056527833838673 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174530907956672828748403284756920030666152731142606107631843731288800164459 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH3)) = N3.frac (174530907956672828748403284756920030666152731142606107631843731288800164459) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174530907956672828748403284756920030666152731142606107631843731288800164459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174530907956672828748403284756920030666152731142606107631843731288800164459 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH3)) = q11EdgeS005G036082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 2 3 q11EdgeS005G036082P02AtanH3 q11EdgeS005G036082P02AtanH2 q11EdgeS005G036082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8cda4acbac802940 : q11EdgeS005G036082P02AtanH1 = N3.frac (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanH1_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 1 5 = q11EdgeS005G036082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH1 = N3.frac (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8cda4acbac802940
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH2 = N3.frac (174530907956672828748403284756920030666152731142606107631843731288800164459) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4d456abb5c02d35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3753161780138293357849 : Int) * (174530907956672828748403284756920030666152731142606107631843731288800164459 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-655042733195818822132755481269646879858888158947035286258395316298898494384002616129378538488691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH2) = N3.frac (-655042733195818822132755481269646879858888158947035286258395316298898494384002616129378538488691) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-655042733195818822132755481269646879858888158947035286258395316298898494384002616129378538488691 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH2)) = N3.frac (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH2)) = q11EdgeS005G036082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 1 4 q11EdgeS005G036082P02AtanH2 q11EdgeS005G036082P02AtanH1 q11EdgeS005G036082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a77f4c90ebbb0542 : q11EdgeS005G036082P02AtanH0 = N3.frac (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanH0_exact : hsum (-q11EdgeS005G036082P02AtanDown ^ 2) 0 6 = q11EdgeS005G036082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge8 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (-3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P02AtanH0 = N3.frac (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a77f4c90ebbb0542
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P02AtanH1 = N3.frac (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8cda4acbac802940
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3753161780138293357849 : Int) * (351782818193754344773045826036706452029587358029900671755003469974367356259421688137659365806046349 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1320297828154136668672736945887992881946620748108894175267040084516113322921907156477910783997705055024023182070136943301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH1) = N3.frac (-1320297828154136668672736945887992881946620748108894175267040084516113322921907156477910783997705055024023182070136943301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1320297828154136668672736945887992881946620748108894175267040084516113322921907156477910783997705055024023182070136943301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH1)) = N3.frac (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P02AtanDown ^ 2)) * q11EdgeS005G036082P02AtanH1)) = q11EdgeS005G036082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P02AtanDown ^ 2) 0 5 q11EdgeS005G036082P02AtanH1 q11EdgeS005G036082P02AtanH0 q11EdgeS005G036082P02AtanH1_exact hBridge33
theorem q11EdgeS005G036082P02AtanP0_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e10b1d816ea535af : q11EdgeS005G036082P02AtanP1 = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP1_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP1 = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e10b1d816ea535af
  have hBridge2 : q11EdgeS005G036082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP0 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3753161780138293357849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3753161780138293357849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP0 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 0 q11EdgeS005G036082P02AtanP0 q11EdgeS005G036082P02AtanP1 q11EdgeS005G036082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_397512729ff0b0a3 : q11EdgeS005G036082P02AtanP2 = N3.frac (14086223347890843090232584675265151569906801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP2_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP2 = N3.frac (14086223347890843090232584675265151569906801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397512729ff0b0a3
  have hBridge2 : q11EdgeS005G036082P02AtanP1 = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e10b1d816ea535af
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3753161780138293357849 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14086223347890843090232584675265151569906801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP1 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (14086223347890843090232584675265151569906801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14086223347890843090232584675265151569906801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14086223347890843090232584675265151569906801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP1 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 1 q11EdgeS005G036082P02AtanP1 q11EdgeS005G036082P02AtanP2 q11EdgeS005G036082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40cb8ca6620ab72b : q11EdgeS005G036082P02AtanP3 = N3.frac (52867875095795587024428835296686722067217840740282125370271831049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP3_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP3 = N3.frac (52867875095795587024428835296686722067217840740282125370271831049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40cb8ca6620ab72b
  have hBridge2 : q11EdgeS005G036082P02AtanP2 = N3.frac (14086223347890843090232584675265151569906801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_397512729ff0b0a3
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14086223347890843090232584675265151569906801 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (52867875095795587024428835296686722067217840740282125370271831049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP2 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (52867875095795587024428835296686722067217840740282125370271831049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52867875095795587024428835296686722067217840740282125370271831049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (52867875095795587024428835296686722067217840740282125370271831049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP2 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 2 q11EdgeS005G036082P02AtanP2 q11EdgeS005G036082P02AtanP3 q11EdgeS005G036082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8142dffffae44223 : q11EdgeS005G036082P02AtanP4 = N3.frac (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP4_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP4 = N3.frac (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8142dffffae44223
  have hBridge2 : q11EdgeS005G036082P02AtanP3 = N3.frac (52867875095795587024428835296686722067217840740282125370271831049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40cb8ca6620ab72b
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52867875095795587024428835296686722067217840740282125370271831049 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP3 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP3 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 3 q11EdgeS005G036082P02AtanP3 q11EdgeS005G036082P02AtanP4 q11EdgeS005G036082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6f070c86ed57ef8 : q11EdgeS005G036082P02AtanP5 = N3.frac (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP5_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP5 = N3.frac (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6f070c86ed57ef8
  have hBridge2 : q11EdgeS005G036082P02AtanP4 = N3.frac (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8142dffffae44223
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (198421688206665111882089325237163923920683569739442341238205511536773391177663826053601 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP4 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP4 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 4 q11EdgeS005G036082P02AtanP4 q11EdgeS005G036082P02AtanP5 q11EdgeS005G036082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_047a55587c7a5dbd : q11EdgeS005G036082P02AtanP6 = N3.frac (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanP6_exact : (q11EdgeS005G036082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P02AtanP6 = N3.frac (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_047a55587c7a5dbd
  have hBridge2 : q11EdgeS005G036082P02AtanP5 = N3.frac (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6f070c86ed57ef8
  have hBridge3 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61263053957 : Int) * (61263053957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3753161780138293357849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P02AtanDown ^ 2) = (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanDown) := pow_two q11EdgeS005G036082P02AtanDown
  have hBridge10 : (q11EdgeS005G036082P02AtanDown ^ 2) = N3.frac (3753161780138293357849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (744708696527772640707448563410526475802743382744675657651622249071724480846556162141897427602033132548064249 : Int) * (3753161780138293357849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P02AtanP5 * (q11EdgeS005G036082P02AtanDown ^ 2)) = N3.frac (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P02AtanP5 * (q11EdgeS005G036082P02AtanDown ^ 2)) = q11EdgeS005G036082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P02AtanDown ^ 2) 5 q11EdgeS005G036082P02AtanP5 q11EdgeS005G036082P02AtanP6 q11EdgeS005G036082P02AtanP5_exact hBridge19
def q11EdgeS005G036082P02AtanSeries : QI := ⟨((1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789 : Rat) / (6435 * 2 ^ 520)), ((1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G036082P02AtanShifted : QI := ⟨((633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557 : Rat) / (613689422607421875 * 2 ^ 520)), ((633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G036082P02AtanPositive : QI := ⟨((2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G036082P02AtanValue : QI := ⟨((-1396552163647 : Rat) / 1099511627776), ((-1396552163645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7dafb14fcf757c32 : q11EdgeS005G036082P02AtanSeries.lo = N3.frac (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a925c5de7f28c7f : q11EdgeS005G036082P02AtanSeries.hi = N3.frac (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanSeries_exact : atser q11EdgeS005G036082P02AtanRatio = q11EdgeS005G036082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P02AtanRatio q11EdgeS005G036082P02AtanDown q11EdgeS005G036082P02AtanUp q11EdgeS005G036082P02AtanH0 q11EdgeS005G036082P02AtanP6 q11EdgeS005G036082P02AtanSeries
    q11EdgeS005G036082P02AtanDown_exact q11EdgeS005G036082P02AtanUp_exact q11EdgeS005G036082P02AtanH0_exact q11EdgeS005G036082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02AtanDown = N3.frac (61263053957) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P02AtanUp = N3.frac (30631526979) (549755813888) := by simp only [q11EdgeS005G036082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P02AtanH0 = N3.frac (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a77f4c90ebbb0542
  have hBridge7 : q11EdgeS005G036082P02AtanP6 = N3.frac (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_047a55587c7a5dbd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61263053957 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (61263053957 : Int) * (1276893391824865615211007253195602884911257746702356744675909341403104459575414484185196539089670521505748046944439872277819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (78226388760703484878945937292840580213463244492960720068143106460418722594275942855277018754900144820358971485604588876498213891279783 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) = N3.frac (78226388760703484878945937292840580213463244492960720068143106460418722594275942855277018754900144820358971485604588876498213891279783) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61263053957 : Int) * (2795012217144643249895045715076561307360444189076905806960259382736692010869882834071698899746633290644289290290627118379200440401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) = N3.frac (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat)) = N3.frac (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((78226388760703484878945937292840580213463244492960720068143106460418722594275942855277018754900144820358971485604588876498213891279783 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) - ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat))) = N3.frac (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((78226388760703484878945937292840580213463244492960720068143106460418722594275942855277018754900144820358971485604588876498213891279783 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (171230984269406479891836020229717023758841353602905590474412996719313476985612462570002567701835528913833558084991925364632382966804625716757 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1229408714924339075849040687070422265350557299357452291581779875996381582673507655758858649205359013477068569588418788529967601312856595393448249342298972312219 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) + ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat))) = N3.frac (1229408714924339075849040687070422265350557299357452291581779875996381582673507655758858649205359013477068569588418788529967601312856595393448249342298972312219) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((30631526979 : Int) * 1099511627776 - (61263053957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P02AtanUp - q11EdgeS005G036082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1229408714924339075849040687070422265350557299357452291581779875996381582673507655758858649205359013477068569588418788529967601312856595393448249342298972312219 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) + ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P02AtanUp - q11EdgeS005G036082P02AtanDown)) = N3.frac (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082P02AtanSeries.lo = N3.frac (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dafb14fcf757c32
  have hBridge52 : q11EdgeS005G036082P02AtanSeries.hi = N3.frac (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a925c5de7f28c7f
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) - ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat))) = q11EdgeS005G036082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanH0) + ((q11EdgeS005G036082P02AtanDown * q11EdgeS005G036082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P02AtanUp - q11EdgeS005G036082P02AtanDown)) = q11EdgeS005G036082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a2cd1abc89cf024 : q11EdgeS005G036082P02AtanShifted.lo = N3.frac (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f5bc806415dd341 : q11EdgeS005G036082P02AtanShifted.hi = N3.frac (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanShifted_exact : atanS q11EdgeS005G036082P02AtanReduced = q11EdgeS005G036082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P02AtanReduced q11EdgeS005G036082P02AtanRatio q11EdgeS005G036082P02AtanIndex q11EdgeS005G036082P02AtanSeries q11EdgeS005G036082P02AtanShifted
    q11EdgeS005G036082P02AtanIndex_exact q11EdgeS005G036082P02AtanRatio_exact q11EdgeS005G036082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P02AtanSeries.lo = N3.frac (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dafb14fcf757c32
  have hBridge9 : q11EdgeS005G036082P02AtanSeries.hi = N3.frac (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a925c5de7f28c7f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1229408714924338906330366260358007172432897271937598770328839809119847013004640903638516433449021069174526544771245163834745097170850484407389112205719512722789 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P02AtanSeries.lo) = N3.frac (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1229408714944427527770324097079362843524276324534944520629828965352160257708696922898163840970833183250282140422832274831733852931188803116944469458244949594779 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P02AtanSeries.hi) = N3.frac (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P02AtanShifted.lo = N3.frac (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a2cd1abc89cf024
  have hBridge21 : q11EdgeS005G036082P02AtanShifted.hi = N3.frac (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5bc806415dd341
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P02AtanSeries.lo) = q11EdgeS005G036082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P02AtanSeries.hi) = q11EdgeS005G036082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_02ad7714df528f55 : q11EdgeS005G036082P02AtanPositive.lo = N3.frac (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df811c1980795d63 : q11EdgeS005G036082P02AtanPositive.hi = N3.frac (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P02AtanPositive_exact : atanP q11EdgeS005G036082P02AtanMagnitude = q11EdgeS005G036082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P02AtanMagnitude q11EdgeS005G036082P02AtanReduced q11EdgeS005G036082P02AtanShifted q11EdgeS005G036082P02AtanPositive
    q11EdgeS005G036082P02AtanReduced_exact q11EdgeS005G036082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02AtanMagnitude = N3.frac (428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (428858221554907770390571 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P02AtanShifted.lo = N3.frac (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a2cd1abc89cf024
  have hBridge24 : q11EdgeS005G036082P02AtanShifted.hi = N3.frac (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f5bc806415dd341
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (633275186782637029844298755796318519139417620324880355519212992984481042368737402988493800282776481046643445845218385440150025405168326642295629491161072197555407644115362219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P02AtanShifted.hi) = N3.frac (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (633275186780721229608156329337550042213826381898725788215162740795919086438646556772339093527426746666764041115447384477104174887500318025750501885217047780162303675299241557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P02AtanShifted.lo) = N3.frac (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P02AtanPositive.lo = N3.frac (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ad7714df528f55
  have hBridge46 : q11EdgeS005G036082P02AtanPositive.hi = N3.frac (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df811c1980795d63
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P02AtanShifted.hi) = q11EdgeS005G036082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P02AtanShifted.lo) = q11EdgeS005G036082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P02AtanValue_exact : atanI q11EdgeS005G036082P02AtanArgument = q11EdgeS005G036082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P02AtanArgument q11EdgeS005G036082P02AtanMagnitude q11EdgeS005G036082P02AtanPositive q11EdgeS005G036082P02AtanValue
    q11EdgeS005G036082P02AtanMagnitude_exact q11EdgeS005G036082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02AtanArgument = N3.frac (-428858221554907770390571) (132961966958450000000000) := by simp only [q11EdgeS005G036082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-428858221554907770390571 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P02AtanPositive.lo = N3.frac (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02ad7714df528f55
  have hBridge10 : q11EdgeS005G036082P02AtanPositive.hi = N3.frac (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df811c1980795d63
  have hBridge11 : (-q11EdgeS005G036082P02AtanPositive.hi) = N3.frac (-2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1396552163647 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (-2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 783891964415062114848681517476267869643748199527675540646542801524114717454306710816408449523714870613777520938943056252313943165905014058084360933280572283811838793793667072 rfl
  have hInt14 : (-2675492381570778331827085608924127002385717172226806520326777494511884067976473312148596780919632058211669569834875939921418690941498977275165050634664330492484626538240434603 : Int) * 1099511627776 < ((-1396552163647 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1322534891766105178504806052432292184807660957101036651385955193845747380532101365250975854888004454512818060297141849442117361421372236371732546570482883716188161206206332927 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P02AtanPositive.hi)) = N3.frac (-1396552163647) 1099511627776 := root129_rdn_cert (-1396552163647 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P02AtanPositive.lo) = N3.frac (-2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-1396552163645 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (-2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 783909755948703431304280849695152527120985016282804432672240873076159846052320539415963767503640508527023682606161300132089824163692899828257961137206825589577543262157144063 rfl
  have hInt19 : (-2675492381568862531580411048184452688993358495951109152750470196540178551086219975955592763674350283451453243583046342332739862517650544130147766505783919822942438031905496661 : Int) * 1099511627776 ≤ (-1396552163645 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1322517100232463862049206720213407527330424140345907759360257122293702251934087536651420536908078816599571898629923605562341480423584350601558946366556630410422456737842855936 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P02AtanPositive.lo)) = N3.frac (-1396552163645) 1099511627776 := root129_rup_cert (-1396552163645 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P02AtanValue.lo = N3.frac (-1396552163647) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P02AtanValue.hi = N3.frac (-1396552163645) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1396552163647 : Int) * 1099511627776 = (-1396552163647 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P02AtanPositive.hi)) = q11EdgeS005G036082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1396552163645 : Int) * 1099511627776 = (-1396552163645 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P02AtanPositive.lo)) = q11EdgeS005G036082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P02 : EV := ⟨⟨((22131445557 : Rat) / 34359738368), ((354103128913 : Rat) / 549755813888)⟩, ⟨((-455150555111 : Rat) / 1099511627776), ((-227575277555 : Rat) / 549755813888)⟩, ⟨((-1396552163647 : Rat) / 1099511627776), ((-1396552163645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P02AtU_exact : edge q11EdgeS005G036082P02U q11EdgeS005G036082Y = q11EdgeS005G036082P02 := by
  refine q11Edge082_exact q11EdgeS005G036082P02U q11EdgeS005G036082Y q11EdgeS005G036082P02LogArgument q11EdgeS005G036082P02AtanArgument q11EdgeS005G036082P02LogValue q11EdgeS005G036082P02AtanValue q11EdgeS005G036082P02
    q11EdgeS005G036082P02LogArgument_exact q11EdgeS005G036082P02AtanArgument_exact q11EdgeS005G036082P02LogValue_exact q11EdgeS005G036082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P02U = N3.frac (-428858221554907770390571) (679239036534770486605000) := by simp only [q11EdgeS005G036082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (679239036534770486605000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-428858221554907770390571 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P02LogValue.lo = N3.frac (-455150555111) (549755813888) := by simp only [q11EdgeS005G036082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P02LogValue.hi = N3.frac (-227575277555) (274877906944) := by simp only [q11EdgeS005G036082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-455150555111 : Int) * (1099511627776 : Int) = (-455150555111 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) = N3.frac (-455150555111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-227575277555 : Int) * (549755813888 : Int) = (-227575277555 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) = N3.frac (-227575277555) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P02AtanValue.lo = N3.frac (-1396552163647) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P02AtanValue.hi = N3.frac (-1396552163645) (1099511627776) := by simp only [q11EdgeS005G036082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-227575277555 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-777331091443 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) - (1 : Rat)) = N3.frac (-777331091443) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-428858221554907770390571 : Int) * (-777331091443 : Int) * (373415609354673716074813576970240000 : Int) = (333364829435580365710904193825983953 : Int) * 679239036534770486605000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) - (1 : Rat))) = N3.frac (333364829435580365710904193825983953) (373415609354673716074813576970240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1396552163647 : Int) * (1166923779233355362733792428032 : Int) = (-290138004122787923827292421875 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.lo) = N3.frac (-290138004122787923827292421875) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (373415609354673716074813576970240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((333364829435580365710904193825983953 : Int) * 1166923779233355362733792428032 + (-290138004122787923827292421875 : Int) * 373415609354673716074813576970240000) * (373415609354673716074813576970240000 : Int) = (240520668116288230086170618825983953 : Int) * 373415609354673716074813576970240000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.lo)) = N3.frac (240520668116288230086170618825983953) (373415609354673716074813576970240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-455150555111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1554662182887 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1554662182887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-428858221554907770390571 : Int) * (-1554662182887 : Int) * (746831218709347432149627153940480000 : Int) = (666729658871589589643363295422358477 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) - (1 : Rat))) = N3.frac (666729658871589589643363295422358477) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1396552163645 : Int) * (1166923779233355362733792428032 : Int) = (-290138004122372417680547265625 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.hi) = N3.frac (-290138004122372417680547265625) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((666729658871589589643363295422358477 : Int) * 1166923779233355362733792428032 + (-290138004122372417680547265625 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (481041336233271242327813045422358477 : Int) * 746831218709347432149627153940480000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.hi)) = N3.frac (481041336233271242327813045422358477) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (373415609354673716074813576970240000 : Nat) := by decide +kernel
  have hInt79 : (708206257824 : Int) * 373415609354673716074813576970240000 ≤ (240520668116288230086170618825983953 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (240520668116288230086170618825983953 : Int) * 1099511627776 < ((708206257824 : Int)+1) * 373415609354673716074813576970240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.lo))) = N3.frac (708206257824) 1099511627776 := root129_rdn_cert (708206257824 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt83 : ((708206257826 : Int)-1) * 746831218709347432149627153940480000 < (481041336233271242327813045422358477 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (481041336233271242327813045422358477 : Int) * 1099511627776 ≤ (708206257826 : Int) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.hi))) = N3.frac (708206257826) 1099511627776 := root129_rup_cert (708206257826 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P02.g.lo = N3.frac (22131445557) (34359738368) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (708206257824 : Int) * 34359738368 = (22131445557 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.lo))) = q11EdgeS005G036082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P02.g.hi = N3.frac (354103128913) (549755813888) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (708206257826 : Int) * 549755813888 = (354103128913 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P02AtanValue.hi))) = q11EdgeS005G036082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P02.l.lo = N3.frac (-455150555111) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-455150555111 : Int) * 1099511627776 = (-455150555111 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.lo) = q11EdgeS005G036082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P02.l.hi = N3.frac (-227575277555) (549755813888) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-227575277555 : Int) * 549755813888 = (-227575277555 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P02LogValue.hi) = q11EdgeS005G036082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P02.a.lo = N3.frac (-1396552163647) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1396552163647 : Int) * 1099511627776 = (-1396552163647 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P02AtanValue.lo = q11EdgeS005G036082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P02.a.hi = N3.frac (-1396552163645) (1099511627776) := by simp only [q11EdgeS005G036082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1396552163645 : Int) * 1099511627776 = (-1396552163645 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P02AtanValue.hi = q11EdgeS005G036082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P02_exact : edge (q11EdgeS005G036082X - pinnedEdge 2) q11EdgeS005G036082Y = q11EdgeS005G036082P02 := by
  rw [q11EdgeS005G036082P02U_exact]
  exact q11EdgeS005G036082P02AtU_exact

end Li2Lean.P0.Q11Data
end
