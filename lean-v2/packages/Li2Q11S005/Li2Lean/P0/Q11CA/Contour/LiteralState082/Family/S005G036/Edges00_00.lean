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

def q11EdgeS005G036082P00U : Rat := ((-259048462421215148739321 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082P00LogArgument : Rat := ((84784990540255666625493291976092313415611541041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082P00AtanArgument : Rat := ((-259048462421215148739321 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082P00U_exact : q11EdgeS005G036082X - pinnedEdge 0 = q11EdgeS005G036082P00U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (8 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-259048462421215148739321 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 0) = N3.frac (-259048462421215148739321) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P00U = N3.frac (-259048462421215148739321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-259048462421215148739321 : Int) * 679239036534770486605000 = (-259048462421215148739321 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 0) = q11EdgeS005G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P00LogArgument_exact : q11EdgeS005G036082P00U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P00LogArgument := by
  have hBridge1 : q11EdgeS005G036082P00U = N3.frac (-259048462421215148739321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-259048462421215148739321 : Int) * (-259048462421215148739321 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (67106105882795717081466889476092313415611541041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00U * q11EdgeS005G036082P00U) = N3.frac (67106105882795717081466889476092313415611541041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00U ^ 2) = (q11EdgeS005G036082P00U * q11EdgeS005G036082P00U) := pow_two q11EdgeS005G036082P00U
  have hBridge8 : (q11EdgeS005G036082P00U ^ 2) = N3.frac (67106105882795717081466889476092313415611541041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67106105882795717081466889476092313415611541041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P00U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P00LogArgument = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 = (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P00U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P00AtanArgument_exact : q11EdgeS005G036082P00U / q11EdgeS005G036082Y = q11EdgeS005G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P00U = N3.frac (-259048462421215148739321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-259048462421215148739321 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-259048462421215148739321 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00U / q11EdgeS005G036082Y) = N3.frac (-259048462421215148739321) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P00AtanArgument = N3.frac (-259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-259048462421215148739321 : Int) * 132961966958450000000000 = (-259048462421215148739321 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P00U / q11EdgeS005G036082Y) = q11EdgeS005G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P00LogK : Int := -2
def q11EdgeS005G036082P00LogDown : Rat := ((25257103333 : Rat) / 34359738368)
def q11EdgeS005G036082P00LogUp : Rat := ((808227306657 : Rat) / 1099511627776)
def q11EdgeS005G036082P00LogY : Rat := ((-9102635035 : Rat) / 59616841701)
theorem q11EdgeS005G036082P00LogK_exact : logRed q11EdgeS005G036082P00LogArgument = q11EdgeS005G036082P00LogK := by
  have hBridge1 : q11EdgeS005G036082P00LogArgument = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-216925255776515750902584757355907976925546963439 : Int) * 84784990540255666625493291976092313415611541041 + (39864270370783764579668858539187253816430847635 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P00LogArgument.num = (84784990540255666625493291976092313415611541041 : Int) ∧ q11EdgeS005G036082P00LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (-216925255776515750902584757355907976925546963439) (39864270370783764579668858539187253816430847635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 84784990540255666625493291976092313415611541041 := by decide +kernel
  have hInt6 : (84784990540255666625493291976092313415611541041 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 84784990540255666625493291976092313415611541041 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57670708594085409486455212362968560553253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84784990540255666625493291976092313415611541041 : Int) * 8 * (57670708594085409486455212362968560553253125000 : Int) = (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P00LogArgument / pow2z (-3 : Int)) = N3.frac (84784990540255666625493291976092313415611541041) (57670708594085409486455212362968560553253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (57670708594085409486455212362968560553253125000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 57670708594085409486455212362968560553253125000 < (84784990540255666625493291976092313415611541041 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G036082P00LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (155 : Int) - 158 = -3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P00LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 84784990540255666625493291976092313415611541041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G036082P00LogArgument (-3) he hBridge43
theorem q11EdgeS005G036082P00LogDown_exact : rdn (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK) = q11EdgeS005G036082P00LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G036082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G036082P00LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082P00LogArgument = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (84784990540255666625493291976092313415611541041 : Int) * 4 * (115341417188170818972910424725937121106506250000 : Int) = (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK) = N3.frac (84784990540255666625493291976092313415611541041) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt18 : (808227306656 : Int) * 115341417188170818972910424725937121106506250000 ≤ (84784990540255666625493291976092313415611541041 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (84784990540255666625493291976092313415611541041 : Int) * 1099511627776 < ((808227306656 : Int)+1) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK)) = N3.frac (808227306656) 1099511627776 := root129_rdn_cert (808227306656 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P00LogDown = N3.frac (25257103333) (34359738368) := by simp only [q11EdgeS005G036082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (808227306656 : Int) * 34359738368 = (25257103333 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK)) = q11EdgeS005G036082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G036082P00LogUp_exact : rup (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK) = q11EdgeS005G036082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G036082P00LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G036082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G036082P00LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G036082P00LogArgument = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115341417188170818972910424725937121106506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (84784990540255666625493291976092313415611541041 : Int) * 4 * (115341417188170818972910424725937121106506250000 : Int) = (84784990540255666625493291976092313415611541041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK) = N3.frac (84784990540255666625493291976092313415611541041) (115341417188170818972910424725937121106506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (115341417188170818972910424725937121106506250000 : Nat) := by decide +kernel
  have hInt25 : ((808227306657 : Int)-1) * 115341417188170818972910424725937121106506250000 < (84784990540255666625493291976092313415611541041 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (84784990540255666625493291976092313415611541041 : Int) * 1099511627776 ≤ (808227306657 : Int) * 115341417188170818972910424725937121106506250000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK)) = N3.frac (808227306657) 1099511627776 := root129_rup_cert (808227306657 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G036082P00LogUp = N3.frac (808227306657) (1099511627776) := by simp only [q11EdgeS005G036082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (808227306657 : Int) * 1099511627776 = (808227306657 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G036082P00LogArgument / pow2z q11EdgeS005G036082P00LogK)) = q11EdgeS005G036082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G036082P00LogY_exact : logCoordinate q11EdgeS005G036082P00LogDown = q11EdgeS005G036082P00LogY := by
  have hBridge1 : q11EdgeS005G036082P00LogDown = N3.frac (25257103333) (34359738368) := by simp only [q11EdgeS005G036082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((25257103333 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-9102635035 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P00LogDown - (1 : Rat)) = N3.frac (-9102635035) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((25257103333 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59616841701 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P00LogDown + (1 : Rat)) = N3.frac (59616841701) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-9102635035 : Int) * 34359738368 * (59616841701 : Int) = (-9102635035 : Int) * 34359738368 * (59616841701 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P00LogDown - (1 : Rat)) / (q11EdgeS005G036082P00LogDown + (1 : Rat))) = N3.frac (-9102635035) (59616841701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P00LogDown = ((q11EdgeS005G036082P00LogDown - (1 : Rat)) / (q11EdgeS005G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P00LogDown = N3.frac (-9102635035) (59616841701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-9102635035 : Int) * 59616841701 = (-9102635035 : Int) * 59616841701 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P00LogDown = q11EdgeS005G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P00LogH0 : Rat := ((14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284 : Rat) / 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359)
def q11EdgeS005G036082P00LogH1 : Rat := ((1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333 : Rat) / 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759)
def q11EdgeS005G036082P00LogH2 : Rat := ((1171890498719575013565179622880174455588025267610178077716457706784 : Rat) / 5761734788182931747642875743832272954558408653473150346564198025795)
def q11EdgeS005G036082P00LogH3 : Rat := ((47173596846016290595979268456578507515693037 : Rat) / 324224127225248187409836771289247456699474559)
def q11EdgeS005G036082P00LogH4 : Rat := ((1475613616283211235868 : Rat) / 13031948652807672769137)
def q11EdgeS005G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P00LogP1 : Rat := ((82857964580409451225 : Rat) / 3554167814402092573401)
def q11EdgeS005G036082P00LogP2 : Rat := ((6865442294408387166596742871305654000625 : Rat) / 12632108852931747561422211868412238572706801)
def q11EdgeS005G036082P00LogP3 : Rat := ((568856574458935139662411804749648692987187665242482057015625 : Rat) / 44896634713113753877736694107783945100455132364725846856344400201)
def q11EdgeS005G036082P00LogP4 : Rat := ((47134297897851499487926985180450587770884894436137728290324620956848067500390625 : Rat) / 159570174072316631141810026022995634597265828352572423459583047173855876454355911653601)
def q11EdgeS005G036082P00LogP5 : Rat := ((3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625 : Rat) / 567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001)
def q11EdgeS005G036082P00LogP6 : Rat := ((323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625 : Rat) / 2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401)
theorem q11EdgeS005G036082P00LogH6_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 6 0 = q11EdgeS005G036082P00LogH6 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P00LogH5_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 5 1 = q11EdgeS005G036082P00LogH5 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3554167814402092573401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH6)) = q11EdgeS005G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 5 0 q11EdgeS005G036082P00LogH6 q11EdgeS005G036082P00LogH5 q11EdgeS005G036082P00LogH6_exact hBridge32
theorem q11EdgeS005G036082P00LogH4_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 4 2 = q11EdgeS005G036082P00LogH4 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH4 = N3.frac (1475613616283211235868) (13031948652807672769137) := by simp only [q11EdgeS005G036082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39095845958423018307411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (1 : Int) * (39095845958423018307411 : Int) = (82857964580409451225 : Int) * 3554167814402092573401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH5) = N3.frac (82857964580409451225) (39095845958423018307411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39095845958423018307411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13031948652807672769137 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39095845958423018307411 + (82857964580409451225 : Int) * 9) * (13031948652807672769137 : Int) = (1475613616283211235868 : Int) * 9 * 39095845958423018307411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH5)) = N3.frac (1475613616283211235868) (13031948652807672769137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13031948652807672769137 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13031948652807672769137 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1475613616283211235868 : Int) * 13031948652807672769137 = (1475613616283211235868 : Int) * 13031948652807672769137 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH5)) = q11EdgeS005G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 4 1 q11EdgeS005G036082P00LogH5 q11EdgeS005G036082P00LogH4 q11EdgeS005G036082P00LogH5_exact hBridge32
theorem q11EdgeS005G036082P00LogH3_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 3 3 = q11EdgeS005G036082P00LogH3 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH3 = N3.frac (47173596846016290595979268456578507515693037) (324224127225248187409836771289247456699474559) := by simp only [q11EdgeS005G036082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH4 = N3.frac (1475613616283211235868) (13031948652807672769137) := by simp only [q11EdgeS005G036082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13031948652807672769137 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46317732460749741058548110184178208099924937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (1475613616283211235868 : Int) * (46317732460749741058548110184178208099924937 : Int) = (122266340752364219633022610342899916538300 : Int) * 3554167814402092573401 * 13031948652807672769137 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH4) = N3.frac (122266340752364219633022610342899916538300) (46317732460749741058548110184178208099924937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46317732460749741058548110184178208099924937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (324224127225248187409836771289247456699474559 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46317732460749741058548110184178208099924937 + (122266340752364219633022610342899916538300 : Int) * 7) * (324224127225248187409836771289247456699474559 : Int) = (47173596846016290595979268456578507515693037 : Int) * 7 * 46317732460749741058548110184178208099924937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH4)) = N3.frac (47173596846016290595979268456578507515693037) (324224127225248187409836771289247456699474559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324224127225248187409836771289247456699474559 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (324224127225248187409836771289247456699474559 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47173596846016290595979268456578507515693037 : Int) * 324224127225248187409836771289247456699474559 = (47173596846016290595979268456578507515693037 : Int) * 324224127225248187409836771289247456699474559 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH4)) = q11EdgeS005G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 3 2 q11EdgeS005G036082P00LogH4 q11EdgeS005G036082P00LogH3 q11EdgeS005G036082P00LogH4_exact hBridge32
theorem q11EdgeS005G036082P00LogH2_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 2 4 = q11EdgeS005G036082P00LogH2 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH2 = N3.frac (1171890498719575013565179622880174455588025267610178077716457706784) (5761734788182931747642875743832272954558408653473150346564198025795) := by simp only [q11EdgeS005G036082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH3 = N3.frac (47173596846016290595979268456578507515693037) (324224127225248187409836771289247456699474559) := by simp only [q11EdgeS005G036082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (324224127225248187409836771289247456699474559 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1152346957636586349528575148766454590911681730694630069312839605159 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (47173596846016290595979268456578507515693037 : Int) * (1152346957636586349528575148766454590911681730694630069312839605159 : Int) = (3908708216597732807320894822743972935268707383109601680723620325 : Int) * 3554167814402092573401 * 324224127225248187409836771289247456699474559 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH3) = N3.frac (3908708216597732807320894822743972935268707383109601680723620325) (1152346957636586349528575148766454590911681730694630069312839605159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1152346957636586349528575148766454590911681730694630069312839605159 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5761734788182931747642875743832272954558408653473150346564198025795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1152346957636586349528575148766454590911681730694630069312839605159 + (3908708216597732807320894822743972935268707383109601680723620325 : Int) * 5) * (5761734788182931747642875743832272954558408653473150346564198025795 : Int) = (1171890498719575013565179622880174455588025267610178077716457706784 : Int) * 5 * 1152346957636586349528575148766454590911681730694630069312839605159 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH3)) = N3.frac (1171890498719575013565179622880174455588025267610178077716457706784) (5761734788182931747642875743832272954558408653473150346564198025795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5761734788182931747642875743832272954558408653473150346564198025795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5761734788182931747642875743832272954558408653473150346564198025795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1171890498719575013565179622880174455588025267610178077716457706784 : Int) * 5761734788182931747642875743832272954558408653473150346564198025795 = (1171890498719575013565179622880174455588025267610178077716457706784 : Int) * 5761734788182931747642875743832272954558408653473150346564198025795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH3)) = q11EdgeS005G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 2 3 q11EdgeS005G036082P00LogH3 q11EdgeS005G036082P00LogH2 q11EdgeS005G036082P00LogH3_exact hBridge32
theorem q11EdgeS005G036082P00LogH1_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 1 5 = q11EdgeS005G036082P00LogH1 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH1 = N3.frac (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333) (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759) := by simp only [q11EdgeS005G036082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH2 = N3.frac (1171890498719575013565179622880174455588025267610178077716457706784) (5761734788182931747642875743832272954558408653473150346564198025795) := by simp only [q11EdgeS005G036082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5761734788182931747642875743832272954558408653473150346564198025795 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (1171890498719575013565179622880174455588025267610178077716457706784 : Int) * (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) = (19420092287004982765380652726945381407853341230968676290415336037633169304284679922080 : Int) * 3554167814402092573401 * 5761734788182931747642875743832272954558408653473150346564198025795 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH2) = N3.frac (19420092287004982765380652726945381407853341230968676290415336037633169304284679922080) (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 + (19420092287004982765380652726945381407853341230968676290415336037633169304284679922080 : Int) * 3) * (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) = (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333 : Int) * 3 * 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH2)) = N3.frac (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333) (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333 : Int) * 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 = (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333 : Int) * 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH2)) = q11EdgeS005G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 1 4 q11EdgeS005G036082P00LogH2 q11EdgeS005G036082P00LogH1 q11EdgeS005G036082P00LogH2_exact hBridge32
theorem q11EdgeS005G036082P00LogH0_exact : hsum (q11EdgeS005G036082P00LogY ^ 2) 0 6 = q11EdgeS005G036082P00LogH0 := by
  have hBridge1 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge8 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P00LogH0 = N3.frac (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284) (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359) := by simp only [q11EdgeS005G036082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P00LogH1 = N3.frac (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333) (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759) := by simp only [q11EdgeS005G036082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (82857964580409451225 : Int) * (1384631581572380604756421986479241366295572094914088299222403628525066778969329701847333 : Int) * (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) = (114727754542840631952435091148013977842770177265728322146300751118668240527119442877864074565315415259832925 : Int) * 3554167814402092573401 * 4095634467856126865973124001256887954663156261049358868795964877462300828995135065775759 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH1) = N3.frac (114727754542840631952435091148013977842770177265728322146300751118668240527119442877864074565315415259832925) (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 + (114727754542840631952435091148013977842770177265728322146300751118668240527119442877864074565315415259832925 : Int) * 1) * (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) = (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284 : Int) * 1 * 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH1)) = N3.frac (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284) (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284 : Int) * 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 = (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284 : Int) * 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P00LogY ^ 2) * q11EdgeS005G036082P00LogH1)) = q11EdgeS005G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 0 5 q11EdgeS005G036082P00LogH1 q11EdgeS005G036082P00LogH0 q11EdgeS005G036082P00LogH1_exact hBridge32
theorem q11EdgeS005G036082P00LogP0_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P00LogP0 := by
  have hBridge1 : q11EdgeS005G036082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P00LogP1_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P00LogP1 := by
  have hBridge1 : q11EdgeS005G036082P00LogP1 = N3.frac (82857964580409451225) (3554167814402092573401) := by simp only [q11EdgeS005G036082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (82857964580409451225 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 1 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP0 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82857964580409451225 : Int) * 3554167814402092573401 = (82857964580409451225 : Int) * 3554167814402092573401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP0 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 0 q11EdgeS005G036082P00LogP0 q11EdgeS005G036082P00LogP1 q11EdgeS005G036082P00LogP0_exact hBridge19
theorem q11EdgeS005G036082P00LogP2_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P00LogP2 := by
  have hBridge1 : q11EdgeS005G036082P00LogP2 = N3.frac (6865442294408387166596742871305654000625) (12632108852931747561422211868412238572706801) := by simp only [q11EdgeS005G036082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP1 = N3.frac (82857964580409451225) (3554167814402092573401) := by simp only [q11EdgeS005G036082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12632108852931747561422211868412238572706801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82857964580409451225 : Int) * (82857964580409451225 : Int) * (12632108852931747561422211868412238572706801 : Int) = (6865442294408387166596742871305654000625 : Int) * 3554167814402092573401 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP1 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (6865442294408387166596742871305654000625) (12632108852931747561422211868412238572706801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12632108852931747561422211868412238572706801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12632108852931747561422211868412238572706801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6865442294408387166596742871305654000625 : Int) * 12632108852931747561422211868412238572706801 = (6865442294408387166596742871305654000625 : Int) * 12632108852931747561422211868412238572706801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP1 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 1 q11EdgeS005G036082P00LogP1 q11EdgeS005G036082P00LogP2 q11EdgeS005G036082P00LogP1_exact hBridge19
theorem q11EdgeS005G036082P00LogP3_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P00LogP3 := by
  have hBridge1 : q11EdgeS005G036082P00LogP3 = N3.frac (568856574458935139662411804749648692987187665242482057015625) (44896634713113753877736694107783945100455132364725846856344400201) := by simp only [q11EdgeS005G036082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP2 = N3.frac (6865442294408387166596742871305654000625) (12632108852931747561422211868412238572706801) := by simp only [q11EdgeS005G036082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (12632108852931747561422211868412238572706801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44896634713113753877736694107783945100455132364725846856344400201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6865442294408387166596742871305654000625 : Int) * (82857964580409451225 : Int) * (44896634713113753877736694107783945100455132364725846856344400201 : Int) = (568856574458935139662411804749648692987187665242482057015625 : Int) * 12632108852931747561422211868412238572706801 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP2 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (568856574458935139662411804749648692987187665242482057015625) (44896634713113753877736694107783945100455132364725846856344400201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44896634713113753877736694107783945100455132364725846856344400201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44896634713113753877736694107783945100455132364725846856344400201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (568856574458935139662411804749648692987187665242482057015625 : Int) * 44896634713113753877736694107783945100455132364725846856344400201 = (568856574458935139662411804749648692987187665242482057015625 : Int) * 44896634713113753877736694107783945100455132364725846856344400201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP2 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 2 q11EdgeS005G036082P00LogP2 q11EdgeS005G036082P00LogP3 q11EdgeS005G036082P00LogP2_exact hBridge19
theorem q11EdgeS005G036082P00LogP4_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P00LogP4 := by
  have hBridge1 : q11EdgeS005G036082P00LogP4 = N3.frac (47134297897851499487926985180450587770884894436137728290324620956848067500390625) (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601) := by simp only [q11EdgeS005G036082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP3 = N3.frac (568856574458935139662411804749648692987187665242482057015625) (44896634713113753877736694107783945100455132364725846856344400201) := by simp only [q11EdgeS005G036082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (44896634713113753877736694107783945100455132364725846856344400201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (568856574458935139662411804749648692987187665242482057015625 : Int) * (82857964580409451225 : Int) * (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 : Int) = (47134297897851499487926985180450587770884894436137728290324620956848067500390625 : Int) * 44896634713113753877736694107783945100455132364725846856344400201 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP3 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (47134297897851499487926985180450587770884894436137728290324620956848067500390625) (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47134297897851499487926985180450587770884894436137728290324620956848067500390625 : Int) * 159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 = (47134297897851499487926985180450587770884894436137728290324620956848067500390625 : Int) * 159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP3 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 3 q11EdgeS005G036082P00LogP3 q11EdgeS005G036082P00LogP4 q11EdgeS005G036082P00LogP3_exact hBridge19
theorem q11EdgeS005G036082P00LogP5_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P00LogP5 := by
  have hBridge1 : q11EdgeS005G036082P00LogP5 = N3.frac (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625) (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001) := by simp only [q11EdgeS005G036082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP4 = N3.frac (47134297897851499487926985180450587770884894436137728290324620956848067500390625) (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601) := by simp only [q11EdgeS005G036082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47134297897851499487926985180450587770884894436137728290324620956848067500390625 : Int) * (82857964580409451225 : Int) * (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 : Int) = (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625 : Int) * 159570174072316631141810026022995634597265828352572423459583047173855876454355911653601 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP4 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625) (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625 : Int) * 567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 = (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625 : Int) * 567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP4 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 4 q11EdgeS005G036082P00LogP4 q11EdgeS005G036082P00LogP5 q11EdgeS005G036082P00LogP4_exact hBridge19
theorem q11EdgeS005G036082P00LogP6_exact : (q11EdgeS005G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P00LogP6 := by
  have hBridge1 : q11EdgeS005G036082P00LogP6 = N3.frac (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625) (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401) := by simp only [q11EdgeS005G036082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P00LogP5 = N3.frac (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625) (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001) := by simp only [q11EdgeS005G036082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge10 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge9.trans hBridge8
  have hInt11 : (567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3905451985742647198684332497041378286752854077661297802042253677061633457087257655790980129384765625 : Int) * (82857964580409451225 : Int) * (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 : Int) = (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625 : Int) * 567139176826367060751914586282934798676756151850965236724794390212453069121441110911274483430967831378467001 * 3554167814402092573401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P00LogP5 * (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625) (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625 : Int) * 2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 = (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625 : Int) * 2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P00LogP5 * (q11EdgeS005G036082P00LogY ^ 2)) = q11EdgeS005G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00LogY ^ 2) 5 q11EdgeS005G036082P00LogP5 q11EdgeS005G036082P00LogP6 q11EdgeS005G036082P00LogP5_exact hBridge19
def q11EdgeS005G036082P00LogPositive : QI := ⟨((-931326155193 : Rat) / 549755813888), ((-1862652310273 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P00LogPositive_exact : logPos q11EdgeS005G036082P00LogArgument q11EdgeS005G036082P00LogK = q11EdgeS005G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P00LogArgument q11EdgeS005G036082P00LogK q11EdgeS005G036082P00LogDown q11EdgeS005G036082P00LogUp q11EdgeS005G036082P00LogY q11EdgeS005G036082P00LogH0 q11EdgeS005G036082P00LogP6 q11EdgeS005G036082P00LogPositive
    q11EdgeS005G036082P00LogDown_exact q11EdgeS005G036082P00LogUp_exact q11EdgeS005G036082P00LogY_exact q11EdgeS005G036082P00LogH0_exact q11EdgeS005G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00LogDown = N3.frac (25257103333) (34359738368) := by simp only [q11EdgeS005G036082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P00LogUp = N3.frac (808227306657) (1099511627776) := by simp only [q11EdgeS005G036082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P00LogY = N3.frac (-9102635035) (59616841701) := by simp only [q11EdgeS005G036082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P00LogH0 = N3.frac (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284) (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359) := by simp only [q11EdgeS005G036082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P00LogP6 = N3.frac (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625) (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401) := by simp only [q11EdgeS005G036082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (25257103333 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59616841701 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-9102635035 : Int) * 1 < (0 : Int) * 59616841701 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G036082P00LogY) = N3.frac (9102635035) (59616841701) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9102635035) (59616841701))
  have hInt18 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-9102635035 : Int) * (14671299959752928524584909472410007143879511408107169398082690099904963681310774622933909149293489753973819284 : Int) * (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) = (-133547489022641097131737455795862696912477926362118503197667356730442572575902031805707115911865965331935617887297014940 : Int) * 59616841701 * 14556572205210087892632474381261993166036741230841441075936389348786295440783655180056045074728174338713986359 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0) = N3.frac (-133547489022641097131737455795862696912477926362118503197667356730442572575902031805707115911865965331935617887297014940) (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-133547489022641097131737455795862696912477926362118503197667356730442572575902031805707115911865965331935617887297014940 : Int) * (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) = (-267094978045282194263474911591725393824955852724237006395334713460885145151804063611414231823731930663871235774594029880 : Int) * 1 * 867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) = N3.frac (-267094978045282194263474911591725393824955852724237006395334713460885145151804063611414231823731930663871235774594029880) (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (120170133338556326555317904665540764083149074154849154100574619992401853298268269688003769089833777488580351591354821535713973631745430362101 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9102635035 : Int) * (323597802305154018683763654071041595207369967595967739892793570357483591734112585032368226023100972505778813281494140625 : Int) * (120170133338556326555317904665540764083149074154849154100574619992401853298268269688003769089833777488580351591354821535713973631745430362101 : Int) = (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 59616841701 * 2015707808562770924960876177051490600953750013125827899860867538921321049440077075377236765201812774382151458670321847610448840401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) = N3.frac (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875) (120170133338556326555317904665540764083149074154849154100574619992401853298268269688003769089833777488580351591354821535713973631745430362101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (59616841701 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-9102635035 : Int) * (-9102635035 : Int) * (3554167814402092573401 : Int) = (82857964580409451225 : Int) * 59616841701 * 59616841701 := by decide +kernel
  have hBridge37 : (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) = N3.frac (82857964580409451225) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G036082P00LogY ^ 2) = (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogY) := pow_two q11EdgeS005G036082P00LogY
  have hBridge39 : (q11EdgeS005G036082P00LogY ^ 2) = N3.frac (82857964580409451225) (3554167814402092573401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3554167814402092573401 - (82857964580409451225 : Int) * 1) * (3554167814402092573401 : Int) = (3471309849821683122176 : Int) * 1 * 3554167814402092573401 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2)) = N3.frac (3471309849821683122176) (3554167814402092573401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (120170133338556326555317904665540764083149074154849154100574619992401853298268269688003769089833777488580351591354821535713973631745430362101 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3554167814402092573401 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (117368618842971309451955731907147968207828443296185766511855670826867093826111366653768869388366728679104291947123177804825707135793025253376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3471309849821683122176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 3554167814402092573401 * (117368618842971309451955731907147968207828443296185766511855670826867093826111366653768869388366728679104291947123177804825707135793025253376 : Int) = (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 120170133338556326555317904665540764083149074154849154100574619992401853298268269688003769089833777488580351591354821535713973631745430362101 * (3471309849821683122176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))) = N3.frac (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875) (117368618842971309451955731907147968207828443296185766511855670826867093826111366653768869388366728679104291947123177804825707135793025253376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (117368618842971309451955731907147968207828443296185766511855670826867093826111366653768869388366728679104291947123177804825707135793025253376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) = (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 1 * 117368618842971309451955731907147968207828443296185766511855670826867093826111366653768869388366728679104291947123177804825707135793025253376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2)))) = N3.frac (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875) (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS005G036082P00LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G036082P00LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS005G036082P00LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G036082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((808227306657 : Int) * 34359738368 - (25257103333 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (808227306656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25257103333 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (808227306656 : Int) = (1 : Int) * 1099511627776 * (25257103333 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) / q11EdgeS005G036082P00LogDown) = N3.frac (1) (808227306656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-267094978045282194263474911591725393824955852724237006395334713460885145151804063611414231823731930663871235774594029880 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 - (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659) * (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) = (-18061742109305870960217926169116277764837349751985017019626718928111970689903179694220167885092665367732561537364001290019036356354008705035 : Int) * 867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) = N3.frac (-18061742109305870960217926169116277764837349751985017019626718928111970689903179694220167885092665367732561537364001290019036356354008705035) (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G036082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-18061742109305870960217926169116277764837349751985017019626718928111970689903179694220167885092665367732561537364001290019036356354008705035 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688) * (27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000 : Int) = (-47404989884627487431401854634744593657879788136753373358155212677694173420322291668057662373589918614866191256659816877124909944494906339070146535867649159 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogK : Rat) * L2.hi)) = N3.frac (-47404989884627487431401854634744593657879788136753373358155212677694173420322291668057662373589918614866191256659816877124909944494906339070146535867649159) (27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-267094978045282194263474911591725393824955852724237006395334713460885145151804063611414231823731930663871235774594029880 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 + (2945592692511898731541871623206683603476893957245870673877909897558767616556569621150051623218677631673673965736851881600341796875 : Int) * 867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659) * (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) = (-18061742103414685575194128706032534518423982545031229105134977580356150894785644461107028642792562121295206274016653358545332593153325111285 : Int) * 867816860867186297343366909359634167187356211508974091654818844152095051771417190257569891528190285155842080679176356659 * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) = N3.frac (-18061742103414685575194128706032534518423982545031229105134977580356150894785644461107028642792562121295206274016653358545332593153325111285) (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (808227306656 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-18061742103414685575194128706032534518423982545031229105134977580356150894785644461107028642792562121295206274016653358545332593153325111285 : Int) * 808227306656 + (1 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688) * (5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608 : Int) = (-1641976554849279718695909078328880187817360470355978517409318795615313445943138099007530944445613429266716783936326357270606996213348026367 : Int) * 58684309421485654725977865953573984103914221648092883255927835413433546913055683326884434694183364339552145973561588902412853567896512626688 * 808227306656 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) / q11EdgeS005G036082P00LogDown)) = N3.frac (-1641976554849279718695909078328880187817360470355978517409318795615313445943138099007530944445613429266716783936326357270606996213348026367) (5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G036082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1641976554849279718695909078328880187817360470355978517409318795615313445943138099007530944445613429266716783936326357270606996213348026367 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608) * (2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000 : Int) = (-4309544534707611711114491866919011509223919484424253340134615462815197278184683467704004295179272391169782852815882517848222708700486886544262723092691211 : Int) * 5334937220135059520543442359415816736719474695281171205084348673948504264823243938807675881289396758141104179414689900219350324354228420608 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) / q11EdgeS005G036082P00LogDown)) + ((q11EdgeS005G036082P00LogK : Rat) * L2.lo)) = N3.frac (-4309544534707611711114491866919011509223919484424253340134615462815197278184683467704004295179272391169782852815882517848222708700486886544262723092691211) (2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-1862652310386 : Int) * 27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000 ≤ (-47404989884627487431401854634744593657879788136753373358155212677694173420322291668057662373589918614866191256659816877124909944494906339070146535867649159 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-47404989884627487431401854634744593657879788136753373358155212677694173420322291668057662373589918614866191256659816877124909944494906339070146535867649159 : Int) * 1099511627776 < ((-1862652310386 : Int)+1) * 27982859335654094088543827988421432544667349647566262844051282602993749100234834350053994509784395379806588160305780841070582183788544000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogK : Rat) * L2.hi))) = N3.frac (-1862652310386) 1099511627776 := root129_rdn_cert (-1862652310386 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-1862652310273 : Int)-1) * 2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000 < (-4309544534707611711114491866919011509223919484424253340134615462815197278184683467704004295179272391169782852815882517848222708700486886544262723092691211 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-4309544534707611711114491866919011509223919484424253340134615462815197278184683467704004295179272391169782852815882517848222708700486886544262723092691211 : Int) * 1099511627776 ≤ (-1862652310273 : Int) * 2543896303241281280776711635311039322242486331596932985822843872999431736384984940913999500889490489073326196391434621915507471253504000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) / q11EdgeS005G036082P00LogDown)) + ((q11EdgeS005G036082P00LogK : Rat) * L2.lo))) = N3.frac (-1862652310273) 1099511627776 := root129_rup_cert (-1862652310273 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G036082P00LogPositive.lo = N3.frac (-931326155193) (549755813888) := by simp only [q11EdgeS005G036082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G036082P00LogPositive.hi = N3.frac (-1862652310273) (1099511627776) := by simp only [q11EdgeS005G036082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-1862652310386 : Int) * 549755813888 = (-931326155193 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogK : Rat) * L2.hi))) = q11EdgeS005G036082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-1862652310273 : Int) * 1099511627776 = (-1862652310273 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G036082P00LogY * q11EdgeS005G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G036082P00LogY) * q11EdgeS005G036082P00LogP6) / ((1 : Rat) - (q11EdgeS005G036082P00LogY ^ 2))))) + ((q11EdgeS005G036082P00LogUp - q11EdgeS005G036082P00LogDown) / q11EdgeS005G036082P00LogDown)) + ((q11EdgeS005G036082P00LogK : Rat) * L2.lo))) = q11EdgeS005G036082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G036082P00LogValue : QI := ⟨((-931326155193 : Rat) / 549755813888), ((-1862652310273 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P00LogValue_exact : logI q11EdgeS005G036082P00LogArgument = q11EdgeS005G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P00LogArgument q11EdgeS005G036082P00LogK q11EdgeS005G036082P00LogPositive q11EdgeS005G036082P00LogValue q11EdgeS005G036082P00LogK_exact q11EdgeS005G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00LogArgument = N3.frac (84784990540255666625493291976092313415611541041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (84784990540255666625493291976092313415611541041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P00LogPositive.lo = N3.frac (-931326155193) (549755813888) := by simp only [q11EdgeS005G036082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P00LogPositive.hi = N3.frac (-1862652310273) (1099511627776) := by simp only [q11EdgeS005G036082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P00LogValue.lo = N3.frac (-931326155193) (549755813888) := by simp only [q11EdgeS005G036082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P00LogValue.hi = N3.frac (-1862652310273) (1099511627776) := by simp only [q11EdgeS005G036082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-931326155193 : Int) * 549755813888 = (-931326155193 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P00LogPositive.lo = q11EdgeS005G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1862652310273 : Int) * 1099511627776 = (-1862652310273 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P00LogPositive.hi = q11EdgeS005G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P00AtanMagnitude : Rat := ((259048462421215148739321 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082P00AtanReduced : Rat := ((132961966958450000000000 : Rat) / 259048462421215148739321)
def q11EdgeS005G036082P00AtanRatio : Rat := ((6875471495684851260679 : Rat) / 651058891800880297478642)
def q11EdgeS005G036082P00AtanDown : Rat := ((1451416483 : Rat) / 137438953472)
def q11EdgeS005G036082P00AtanUp : Rat := ((11611331865 : Rat) / 1099511627776)
def q11EdgeS005G036082P00AtanIndex : Nat := 2
theorem q11EdgeS005G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P00AtanArgument = q11EdgeS005G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P00AtanArgument = N3.frac (-259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-259048462421215148739321 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P00AtanArgument) = N3.frac (259048462421215148739321) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-259048462421215148739321) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082P00AtanMagnitude = N3.frac (259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (259048462421215148739321 : Int) * 132961966958450000000000 = (259048462421215148739321 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P00AtanArgument) = q11EdgeS005G036082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P00AtanMagnitude = q11EdgeS005G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P00AtanMagnitude = N3.frac (259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (259048462421215148739321 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (259048462421215148739321 : Int) = (132961966958450000000000 : Int) * 1 * (259048462421215148739321 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P00AtanMagnitude) = N3.frac (132961966958450000000000) (259048462421215148739321) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P00AtanReduced = N3.frac (132961966958450000000000) (259048462421215148739321) := by simp only [q11EdgeS005G036082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 259048462421215148739321 = (132961966958450000000000 : Int) * 259048462421215148739321 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P00AtanMagnitude) = q11EdgeS005G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P00AtanIndex_exact : atIdx q11EdgeS005G036082P00AtanReduced = q11EdgeS005G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P00AtanReduced = N3.frac (132961966958450000000000) (259048462421215148739321) := by simp only [q11EdgeS005G036082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (259048462421215148739321 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 259048462421215148739321 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (259048462421215148739321 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 259048462421215148739321 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (259048462421215148739321 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (132961966958450000000000 : Int) * 8 < (5 : Int) * 259048462421215148739321 := by decide +kernel
  have hBridge37 : q11EdgeS005G036082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G036082P00AtanIndex]
theorem q11EdgeS005G036082P00AtanRatio_exact : (q11EdgeS005G036082P00AtanReduced - (q11EdgeS005G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P00AtanReduced * ((q11EdgeS005G036082P00AtanIndex : Rat) / 4)) = q11EdgeS005G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P00AtanReduced = N3.frac (132961966958450000000000) (259048462421215148739321) := by simp only [q11EdgeS005G036082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G036082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G036082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G036082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (518096924842430297478642 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 2 - (1 : Int) * 259048462421215148739321) * (518096924842430297478642 : Int) = (6875471495684851260679 : Int) * 259048462421215148739321 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P00AtanReduced - ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6875471495684851260679) (518096924842430297478642) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (1 : Int) * (259048462421215148739321 : Int) = (66480983479225000000000 : Int) * 259048462421215148739321 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P00AtanReduced * ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (66480983479225000000000) (259048462421215148739321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 259048462421215148739321 + (66480983479225000000000 : Int) * 1) * (259048462421215148739321 : Int) = (325529445900440148739321 : Int) * 1 * 259048462421215148739321 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P00AtanReduced * ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (325529445900440148739321) (259048462421215148739321) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (518096924842430297478642 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (259048462421215148739321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (651058891800880297478642 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (325529445900440148739321 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6875471495684851260679 : Int) * 259048462421215148739321 * (651058891800880297478642 : Int) = (6875471495684851260679 : Int) * 518096924842430297478642 * (325529445900440148739321 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P00AtanReduced - ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P00AtanReduced * ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6875471495684851260679) (651058891800880297478642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P00AtanRatio = N3.frac (6875471495684851260679) (651058891800880297478642) := by simp only [q11EdgeS005G036082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (651058891800880297478642 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (651058891800880297478642 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (6875471495684851260679 : Int) * 651058891800880297478642 = (6875471495684851260679 : Int) * 651058891800880297478642 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P00AtanReduced - ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P00AtanReduced * ((q11EdgeS005G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P00AtanDown_exact : rdn q11EdgeS005G036082P00AtanRatio = q11EdgeS005G036082P00AtanDown := by
  have hBridge1 : q11EdgeS005G036082P00AtanRatio = N3.frac (6875471495684851260679) (651058891800880297478642) := by simp only [q11EdgeS005G036082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (651058891800880297478642 : Nat) := by decide +kernel
  have hInt3 : (11611331864 : Int) * 651058891800880297478642 ≤ (6875471495684851260679 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6875471495684851260679 : Int) * 1099511627776 < ((11611331864 : Int)+1) * 651058891800880297478642 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P00AtanRatio) = N3.frac (11611331864) 1099511627776 := root129_rdn_cert (11611331864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11611331864 : Int) * 137438953472 = (1451416483 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P00AtanRatio) = q11EdgeS005G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P00AtanUp_exact : rup q11EdgeS005G036082P00AtanRatio = q11EdgeS005G036082P00AtanUp := by
  have hBridge1 : q11EdgeS005G036082P00AtanRatio = N3.frac (6875471495684851260679) (651058891800880297478642) := by simp only [q11EdgeS005G036082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (651058891800880297478642 : Nat) := by decide +kernel
  have hInt3 : ((11611331865 : Int)-1) * 651058891800880297478642 < (6875471495684851260679 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (6875471495684851260679 : Int) * 1099511627776 ≤ (11611331865 : Int) * 651058891800880297478642 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P00AtanRatio) = N3.frac (11611331865) 1099511627776 := root129_rup_cert (11611331865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P00AtanUp = N3.frac (11611331865) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (11611331865 : Int) * 1099511627776 = (11611331865 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P00AtanRatio) = q11EdgeS005G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P00AtanH0 : Rat := ((757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407 : Rat) / (315 * 2 ^ 370))
def q11EdgeS005G036082P00AtanH1 : Rat := ((13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177 : Rat) / (315 * 2 ^ 296))
def q11EdgeS005G036082P00AtanH2 : Rat := ((424585338083976798132391976173643234569298077646350718621588401984727 : Rat) / (315 * 2 ^ 222))
def q11EdgeS005G036082P00AtanH3 : Rat := ((3211028784865650463493630197769350396895438765 : Rat) / (63 * 2 ^ 148))
def q11EdgeS005G036082P00AtanH4 : Rat := ((18887742341636388418093 : Rat) / (9 * 2 ^ 74))
def q11EdgeS005G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P00AtanP1 : Rat := ((2106609807124089289 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G036082P00AtanP2 : Rat := ((4437804879471392675317512597644525521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G036082P00AtanP3 : Rat := ((9348723281197572837986174689963960549890636693643244569 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G036082P00AtanP4 : Rat := ((19694112148260102070120051614284680380068151336562891703426389221220321441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G036082P00AtanP5 : Rat := ((41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G036082P00AtanP6 : Rat := ((87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G036082P00AtanH6_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 6 0 = q11EdgeS005G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P00AtanH5_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 5 1 = q11EdgeS005G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2106609807124089289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH6)) = q11EdgeS005G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 5 0 q11EdgeS005G036082P00AtanH6 q11EdgeS005G036082P00AtanH5 q11EdgeS005G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_acae1cd8b6593c28 : q11EdgeS005G036082P00AtanH4 = N3.frac (18887742341636388418093) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanH4_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 4 2 = q11EdgeS005G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH4 = N3.frac (18887742341636388418093) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_acae1cd8b6593c28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2106609807124089289 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-191509982465826299 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH5) = N3.frac (-191509982465826299) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-191509982465826299 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18887742341636388418093 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH5)) = N3.frac (18887742341636388418093) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18887742341636388418093 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18887742341636388418093 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH5)) = q11EdgeS005G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 4 1 q11EdgeS005G036082P00AtanH5 q11EdgeS005G036082P00AtanH4 q11EdgeS005G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07305bbcc424d438 : q11EdgeS005G036082P00AtanH3 = N3.frac (3211028784865650463493630197769350396895438765) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanH3_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 3 3 = q11EdgeS005G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH3 = N3.frac (3211028784865650463493630197769350396895438765) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07305bbcc424d438
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH4 = N3.frac (18887742341636388418093) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_acae1cd8b6593c28
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2106609807124089289 : Int) * (18887742341636388418093 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-39789103251324126787604784573379995105877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH4) = N3.frac (-39789103251324126787604784573379995105877) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-39789103251324126787604784573379995105877 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3211028784865650463493630197769350396895438765 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH4)) = N3.frac (3211028784865650463493630197769350396895438765) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3211028784865650463493630197769350396895438765 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3211028784865650463493630197769350396895438765 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH4)) = q11EdgeS005G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 3 2 q11EdgeS005G036082P00AtanH4 q11EdgeS005G036082P00AtanH3 q11EdgeS005G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b96e20e0a4b52125 : q11EdgeS005G036082P00AtanH2 = N3.frac (424585338083976798132391976173643234569298077646350718621588401984727) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanH2_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 2 4 = q11EdgeS005G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH2 = N3.frac (424585338083976798132391976173643234569298077646350718621588401984727) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b96e20e0a4b52125
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH3 = N3.frac (3211028784865650463493630197769350396895438765) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07305bbcc424d438
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2106609807124089289 : Int) * (3211028784865650463493630197769350396895438765 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-6764384729155726722702289383189708097389401732659591158691888085 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH3) = N3.frac (-6764384729155726722702289383189708097389401732659591158691888085) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-6764384729155726722702289383189708097389401732659591158691888085 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424585338083976798132391976173643234569298077646350718621588401984727 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH3)) = N3.frac (424585338083976798132391976173643234569298077646350718621588401984727) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424585338083976798132391976173643234569298077646350718621588401984727 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424585338083976798132391976173643234569298077646350718621588401984727 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH3)) = q11EdgeS005G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 2 3 q11EdgeS005G036082P00AtanH3 q11EdgeS005G036082P00AtanH2 q11EdgeS005G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a1c65e7e143f4a5 : q11EdgeS005G036082P00AtanH1 = N3.frac (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanH1_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 1 5 = q11EdgeS005G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH1 = N3.frac (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a1c65e7e143f4a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH2 = N3.frac (424585338083976798132391976173643234569298077646350718621588401984727) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b96e20e0a4b52125
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2106609807124089289 : Int) * (424585338083976798132391976173643234569298077646350718621588401984727 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-894435637168802605228821524548252221055577080993414321293938103656876127270619962289103 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH2) = N3.frac (-894435637168802605228821524548252221055577080993414321293938103656876127270619962289103) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-894435637168802605228821524548252221055577080993414321293938103656876127270619962289103 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH2)) = N3.frac (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH2)) = q11EdgeS005G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 1 4 q11EdgeS005G036082P00AtanH2 q11EdgeS005G036082P00AtanH1 q11EdgeS005G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82c3d36e27fe3ffa : q11EdgeS005G036082P00AtanH0 = N3.frac (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanH0_exact : hsum (-q11EdgeS005G036082P00AtanDown ^ 2) 0 6 = q11EdgeS005G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge8 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (-2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P00AtanH0 = N3.frac (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_82c3d36e27fe3ffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P00AtanH1 = N3.frac (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a1c65e7e143f4a5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2106609807124089289 : Int) * (13367154159057896138531446008661995929679205756351713230478377760784470403569626514366256177 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-28159378044810922541768661981404580213013052126536158272967793221021220391670180037111679668505784853595788153 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH1) = N3.frac (-28159378044810922541768661981404580213013052126536158272967793221021220391670180037111679668505784853595788153) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-28159378044810922541768661981404580213013052126536158272967793221021220391670180037111679668505784853595788153 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH1)) = N3.frac (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P00AtanDown ^ 2)) * q11EdgeS005G036082P00AtanH1)) = q11EdgeS005G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P00AtanDown ^ 2) 0 5 q11EdgeS005G036082P00AtanH1 q11EdgeS005G036082P00AtanH0 q11EdgeS005G036082P00AtanH1_exact hBridge33
theorem q11EdgeS005G036082P00AtanP0_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_61186fb499d58791 : q11EdgeS005G036082P00AtanP1 = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP1_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP1 = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_61186fb499d58791
  have hBridge2 : q11EdgeS005G036082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP0 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2106609807124089289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2106609807124089289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP0 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 0 q11EdgeS005G036082P00AtanP0 q11EdgeS005G036082P00AtanP1 q11EdgeS005G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a11ed4fa4ceb3da : q11EdgeS005G036082P00AtanP2 = N3.frac (4437804879471392675317512597644525521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP2_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP2 = N3.frac (4437804879471392675317512597644525521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a11ed4fa4ceb3da
  have hBridge2 : q11EdgeS005G036082P00AtanP1 = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_61186fb499d58791
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2106609807124089289 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4437804879471392675317512597644525521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP1 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (4437804879471392675317512597644525521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4437804879471392675317512597644525521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4437804879471392675317512597644525521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP1 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 1 q11EdgeS005G036082P00AtanP1 q11EdgeS005G036082P00AtanP2 q11EdgeS005G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c2b776511c59b79 : q11EdgeS005G036082P00AtanP3 = N3.frac (9348723281197572837986174689963960549890636693643244569) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP3_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP3 = N3.frac (9348723281197572837986174689963960549890636693643244569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c2b776511c59b79
  have hBridge2 : q11EdgeS005G036082P00AtanP2 = N3.frac (4437804879471392675317512597644525521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a11ed4fa4ceb3da
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4437804879471392675317512597644525521 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9348723281197572837986174689963960549890636693643244569 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP2 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (9348723281197572837986174689963960549890636693643244569) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9348723281197572837986174689963960549890636693643244569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9348723281197572837986174689963960549890636693643244569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP2 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 2 q11EdgeS005G036082P00AtanP2 q11EdgeS005G036082P00AtanP3 q11EdgeS005G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ed46134ca6af05f8 : q11EdgeS005G036082P00AtanP4 = N3.frac (19694112148260102070120051614284680380068151336562891703426389221220321441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP4_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP4 = N3.frac (19694112148260102070120051614284680380068151336562891703426389221220321441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed46134ca6af05f8
  have hBridge2 : q11EdgeS005G036082P00AtanP3 = N3.frac (9348723281197572837986174689963960549890636693643244569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8c2b776511c59b79
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9348723281197572837986174689963960549890636693643244569 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (19694112148260102070120051614284680380068151336562891703426389221220321441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP3 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (19694112148260102070120051614284680380068151336562891703426389221220321441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19694112148260102070120051614284680380068151336562891703426389221220321441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (19694112148260102070120051614284680380068151336562891703426389221220321441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP3 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 3 q11EdgeS005G036082P00AtanP3 q11EdgeS005G036082P00AtanP4 q11EdgeS005G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_acbc93e1f3dc7259 : q11EdgeS005G036082P00AtanP5 = N3.frac (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP5_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP5 = N3.frac (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_acbc93e1f3dc7259
  have hBridge2 : q11EdgeS005G036082P00AtanP4 = N3.frac (19694112148260102070120051614284680380068151336562891703426389221220321441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ed46134ca6af05f8
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19694112148260102070120051614284680380068151336562891703426389221220321441 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP4 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP4 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 4 q11EdgeS005G036082P00AtanP4 q11EdgeS005G036082P00AtanP5 q11EdgeS005G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe5d2ebdb903066d : q11EdgeS005G036082P00AtanP6 = N3.frac (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanP6_exact : (q11EdgeS005G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P00AtanP6 = N3.frac (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fe5d2ebdb903066d
  have hBridge2 : q11EdgeS005G036082P00AtanP5 = N3.frac (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_acbc93e1f3dc7259
  have hBridge3 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1451416483 : Int) * (1451416483 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2106609807124089289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P00AtanDown ^ 2) = (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanDown) := pow_two q11EdgeS005G036082P00AtanDown
  have hBridge10 : (q11EdgeS005G036082P00AtanDown ^ 2) = N3.frac (2106609807124089289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41487809794126397381699761050946914327971943165918452005615455971284001157601465286965145449 : Int) * (2106609807124089289 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P00AtanP5 * (q11EdgeS005G036082P00AtanDown ^ 2)) = N3.frac (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P00AtanP5 * (q11EdgeS005G036082P00AtanDown ^ 2)) = q11EdgeS005G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P00AtanDown ^ 2) 5 q11EdgeS005G036082P00AtanP5 q11EdgeS005G036082P00AtanP6 q11EdgeS005G036082P00AtanP5_exact hBridge19
def q11EdgeS005G036082P00AtanSeries : QI := ⟨((269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207 : Rat) / (4095 * 2 ^ 481)), ((269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS005G036082P00AtanShifted : QI := ⟨((1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991 : Rat) / (390529632568359375 * 2 ^ 481)), ((231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS005G036082P00AtanPositive : QI := ⟨((534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Rat) / (78105926513671875 * 2 ^ 481)), ((2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS005G036082P00AtanValue : QI := ⟨((-1205711988643 : Rat) / 1099511627776), ((-1205711988641 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9a04541dfc61f557 : q11EdgeS005G036082P00AtanSeries.lo = N3.frac (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51facbb946edf822 : q11EdgeS005G036082P00AtanSeries.hi = N3.frac (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanSeries_exact : atser q11EdgeS005G036082P00AtanRatio = q11EdgeS005G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P00AtanRatio q11EdgeS005G036082P00AtanDown q11EdgeS005G036082P00AtanUp q11EdgeS005G036082P00AtanH0 q11EdgeS005G036082P00AtanP6 q11EdgeS005G036082P00AtanSeries
    q11EdgeS005G036082P00AtanDown_exact q11EdgeS005G036082P00AtanUp_exact q11EdgeS005G036082P00AtanH0_exact q11EdgeS005G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00AtanDown = N3.frac (1451416483) (137438953472) := by simp only [q11EdgeS005G036082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P00AtanUp = N3.frac (11611331865) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P00AtanH0 = N3.frac (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_82c3d36e27fe3ffa
  have hBridge7 : q11EdgeS005G036082P00AtanP6 = N3.frac (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fe5d2ebdb903066d
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (1451416483 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G036082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (1451416483 : Int) * (757517736121482835065489092638387146970087149923741121337070807984208321920576429343613637239322487065127350070407 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (1099473728371564677215621253512069063647727997345810056533527569646407962141294846410605703872735273478880130386299930318581 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) = N3.frac (1099473728371564677215621253512069063647727997345810056533527569646407962141294846410605703872735273478880130386299930318581) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1451416483 : Int) * (87398626988405512541388219986707981319976405269872390396695568361241033159690035491812787442862504209547995761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) = N3.frac (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat)) = N3.frac (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((1099473728371564677215621253512069063647727997345810056533527569646407962141294846410605703872735273478880130386299930318581 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) - ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat))) = N3.frac (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((1099473728371564677215621253512069063647727997345810056533527569646407962141294846410605703872735273478880130386299930318581 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (126851807802540410790634082190738004995469851779780850728374856652558533863923688683672091244746059312394847027129528563 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (269990129950195280030133398000682222468020417207209515591186583773366345404175332158604965782393069078092293421589513288942844795380916267234736897 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) + ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat))) = N3.frac (269990129950195280030133398000682222468020417207209515591186583773366345404175332158604965782393069078092293421589513288942844795380916267234736897) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((11611331865 : Int) * 137438953472 - (1451416483 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G036082P00AtanUp - q11EdgeS005G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((269990129950195280030133398000682222468020417207209515591186583773366345404175332158604965782393069078092293421589513288942844795380916267234736897 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) + ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P00AtanUp - q11EdgeS005G036082P00AtanDown)) = N3.frac (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G036082P00AtanSeries.lo = N3.frac (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a04541dfc61f557
  have hBridge52 : q11EdgeS005G036082P00AtanSeries.hi = N3.frac (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51facbb946edf822
  have hInt53 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) - ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat))) = q11EdgeS005G036082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanH0) + ((q11EdgeS005G036082P00AtanDown * q11EdgeS005G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P00AtanUp - q11EdgeS005G036082P00AtanDown)) = q11EdgeS005G036082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_87ce51010acb86e2 : q11EdgeS005G036082P00AtanShifted.lo = N3.frac (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efd485c8692eadc0 : q11EdgeS005G036082P00AtanShifted.hi = N3.frac (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanShifted_exact : atanS q11EdgeS005G036082P00AtanReduced = q11EdgeS005G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P00AtanReduced q11EdgeS005G036082P00AtanRatio q11EdgeS005G036082P00AtanIndex q11EdgeS005G036082P00AtanSeries q11EdgeS005G036082P00AtanShifted
    q11EdgeS005G036082P00AtanIndex_exact q11EdgeS005G036082P00AtanRatio_exact q11EdgeS005G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P00AtanSeries.lo = N3.frac (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a04541dfc61f557
  have hBridge9 : q11EdgeS005G036082P00AtanSeries.hi = N3.frac (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_51facbb946edf822
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (269990129950195280030133318084043306867561619107737735426243436627359724142239373282445274670516734806168422708172029098925477986627289175631742207 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G036082P00AtanSeries.lo) = N3.frac (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (269990129973448440780059259069428167728187437271101401310050392030028082635774690633795313407555196833349026241677970523143313534738917780275182337 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G036082P00AtanSeries.hi) = N3.frac (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P00AtanShifted.lo = N3.frac (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87ce51010acb86e2
  have hBridge21 : q11EdgeS005G036082P00AtanShifted.hi = N3.frac (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_efd485c8692eadc0
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G036082P00AtanSeries.lo) = q11EdgeS005G036082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G036082P00AtanSeries.hi) = q11EdgeS005G036082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af5cc42f840bc7e5 : q11EdgeS005G036082P00AtanPositive.lo = N3.frac (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a80ba93b118ee94e : q11EdgeS005G036082P00AtanPositive.hi = N3.frac (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P00AtanPositive_exact : atanP q11EdgeS005G036082P00AtanMagnitude = q11EdgeS005G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P00AtanMagnitude q11EdgeS005G036082P00AtanReduced q11EdgeS005G036082P00AtanShifted q11EdgeS005G036082P00AtanPositive
    q11EdgeS005G036082P00AtanReduced_exact q11EdgeS005G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00AtanMagnitude = N3.frac (259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (259048462421215148739321 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P00AtanShifted.lo = N3.frac (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_87ce51010acb86e2
  have hBridge24 : q11EdgeS005G036082P00AtanShifted.hi = N3.frac (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_efd485c8692eadc0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) - (231249322467002475551848189617745297578470782039975914141391729681741042095476281352548464835517871394084607409599153883707872166230309837280652344898024193990717 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P00AtanShifted.hi) = N3.frac (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (1156246612332794783538555650922619993252419265550815535488921236319252994117377762501317131032030776337644305652503602835667273532377216296259184513986221294902991 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P00AtanShifted.lo) = N3.frac (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P00AtanPositive.lo = N3.frac (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af5cc42f840bc7e5
  have hBridge46 : q11EdgeS005G036082P00AtanPositive.hi = N3.frac (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a80ba93b118ee94e
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P00AtanShifted.hi) = q11EdgeS005G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P00AtanShifted.lo) = q11EdgeS005G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P00AtanValue_exact : atanI q11EdgeS005G036082P00AtanArgument = q11EdgeS005G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P00AtanArgument q11EdgeS005G036082P00AtanMagnitude q11EdgeS005G036082P00AtanPositive q11EdgeS005G036082P00AtanValue
    q11EdgeS005G036082P00AtanMagnitude_exact q11EdgeS005G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00AtanArgument = N3.frac (-259048462421215148739321) (132961966958450000000000) := by simp only [q11EdgeS005G036082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-259048462421215148739321 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P00AtanPositive.lo = N3.frac (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_af5cc42f840bc7e5
  have hBridge10 : q11EdgeS005G036082P00AtanPositive.hi = N3.frac (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a80ba93b118ee94e
  have hBridge11 : (-q11EdgeS005G036082P00AtanPositive.hi) = N3.frac (-2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849) (((390529632568359375 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : (-1205711988643 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (-2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1191420861306333699709299321528630821089893798939861895477928997325907314635156495360484339037192748567571033529626135772112544393267281001759449207140076461490176 rfl
  have hInt14 : (-2673779934884748543668482051845012725888282452490012128875448447545770550090617906729452524758477872038533904500948407884712953316765054411876129399896337918828849 : Int) * 1099511627776 < ((-1205711988643 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1246849767345092269892835508183858501961655997014471765175804780610245576612962899779715988272415638788136379751272935111993035060522530767584550792859923538509823 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P00AtanPositive.hi)) = N3.frac (-1205711988643) 1099511627776 := root129_rdn_cert (-1205711988643 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P00AtanPositive.lo) = N3.frac (-534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307) (((78105926513671875 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((-1205711988641 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (-534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 238284175478356705355579445448022691779177633751196691182130652496475419782472079525147802057053289595261850394449668692101412290606211134876854134239292207136767 rfl
  have hInt19 : (-534755986976506189887121080307129820280067426738477129408430657295309333085469118715669313431335738886010834293781639873012465790317245233462304858424697836986307 : Int) * 1099511627776 ≤ (-1205711988641 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249369950251928488564847520494475172831132325439670040948616103090755158467151799502892263404868387875879632261730145484719703600151751218991945865760707792863232 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P00AtanPositive.lo)) = N3.frac (-1205711988641) 1099511627776 := root129_rup_cert (-1205711988641 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P00AtanValue.lo = N3.frac (-1205711988643) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P00AtanValue.hi = N3.frac (-1205711988641) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1205711988643 : Int) * 1099511627776 = (-1205711988643 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P00AtanPositive.hi)) = q11EdgeS005G036082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1205711988641 : Int) * 1099511627776 = (-1205711988641 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P00AtanPositive.lo)) = q11EdgeS005G036082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P00 : EV := ⟨⟨((269250991051 : Rat) / 549755813888), ((134625495531 : Rat) / 274877906944)⟩, ⟨((-931326155193 : Rat) / 1099511627776), ((-1862652310273 : Rat) / 2199023255552)⟩, ⟨((-1205711988643 : Rat) / 1099511627776), ((-1205711988641 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P00AtU_exact : edge q11EdgeS005G036082P00U q11EdgeS005G036082Y = q11EdgeS005G036082P00 := by
  refine q11Edge082_exact q11EdgeS005G036082P00U q11EdgeS005G036082Y q11EdgeS005G036082P00LogArgument q11EdgeS005G036082P00AtanArgument q11EdgeS005G036082P00LogValue q11EdgeS005G036082P00AtanValue q11EdgeS005G036082P00
    q11EdgeS005G036082P00LogArgument_exact q11EdgeS005G036082P00AtanArgument_exact q11EdgeS005G036082P00LogValue_exact q11EdgeS005G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P00U = N3.frac (-259048462421215148739321) (679239036534770486605000) := by simp only [q11EdgeS005G036082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-259048462421215148739321 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P00LogValue.lo = N3.frac (-931326155193) (549755813888) := by simp only [q11EdgeS005G036082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P00LogValue.hi = N3.frac (-1862652310273) (1099511627776) := by simp only [q11EdgeS005G036082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-931326155193 : Int) * (1099511627776 : Int) = (-931326155193 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) = N3.frac (-931326155193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1862652310273 : Int) * (2199023255552 : Int) = (-1862652310273 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) = N3.frac (-1862652310273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P00AtanValue.lo = N3.frac (-1205711988643) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P00AtanValue.hi = N3.frac (-1205711988641) (1099511627776) := by simp only [q11EdgeS005G036082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1862652310273 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4061675565825 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-4061675565825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-259048462421215148739321 : Int) * (-4061675565825 : Int) * (59746497496747794571970172315238400 : Int) = (42086832407231411549593726324052193 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (42086832407231411549593726324052193) (59746497496747794571970172315238400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1205711988643 : Int) * (1166923779233355362733792428032 : Int) = (-250490371242746261957630234375 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.lo) = N3.frac (-250490371242746261957630234375) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (59746497496747794571970172315238400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((42086832407231411549593726324052193 : Int) * 1166923779233355362733792428032 + (-250490371242746261957630234375 : Int) * 59746497496747794571970172315238400) * (59746497496747794571970172315238400 : Int) = (29261725399602802937363058324052193 : Int) * 59746497496747794571970172315238400 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.lo)) = N3.frac (29261725399602802937363058324052193) (59746497496747794571970172315238400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-931326155193 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2030837782969 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-2030837782969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-259048462421215148739321 : Int) * (-2030837782969 : Int) * (746831218709347432149627153940480000 : Int) = (526085405105028882496720234954424049 : Int) * 679239036534770486605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (526085405105028882496720234954424049) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1205711988641 : Int) * (1166923779233355362733792428032 : Int) = (-250490371242330755810885078125 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.hi) = N3.frac (-250490371242330755810885078125) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (746831218709347432149627153940480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((526085405105028882496720234954424049 : Int) * 1166923779233355362733792428032 + (-250490371242330755810885078125 : Int) * 746831218709347432149627153940480000) * (746831218709347432149627153940480000 : Int) = (365771567509937198777753784954424049 : Int) * 746831218709347432149627153940480000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.hi)) = N3.frac (365771567509937198777753784954424049) (746831218709347432149627153940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59746497496747794571970172315238400 : Nat) := by decide +kernel
  have hInt79 : (538501982102 : Int) * 59746497496747794571970172315238400 ≤ (29261725399602802937363058324052193 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (29261725399602802937363058324052193 : Int) * 1099511627776 < ((538501982102 : Int)+1) * 59746497496747794571970172315238400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.lo))) = N3.frac (538501982102) 1099511627776 := root129_rdn_cert (538501982102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (746831218709347432149627153940480000 : Nat) := by decide +kernel
  have hInt83 : ((538501982124 : Int)-1) * 746831218709347432149627153940480000 < (365771567509937198777753784954424049 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (365771567509937198777753784954424049 : Int) * 1099511627776 ≤ (538501982124 : Int) * 746831218709347432149627153940480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.hi))) = N3.frac (538501982124) 1099511627776 := root129_rup_cert (538501982124 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P00.g.lo = N3.frac (269250991051) (549755813888) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (538501982102 : Int) * 549755813888 = (269250991051 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.lo))) = q11EdgeS005G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P00.g.hi = N3.frac (134625495531) (274877906944) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (538501982124 : Int) * 274877906944 = (134625495531 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P00AtanValue.hi))) = q11EdgeS005G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P00.l.lo = N3.frac (-931326155193) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-931326155193 : Int) * 1099511627776 = (-931326155193 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.lo) = q11EdgeS005G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P00.l.hi = N3.frac (-1862652310273) (2199023255552) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1862652310273 : Int) * 2199023255552 = (-1862652310273 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P00LogValue.hi) = q11EdgeS005G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P00.a.lo = N3.frac (-1205711988643) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1205711988643 : Int) * 1099511627776 = (-1205711988643 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P00AtanValue.lo = q11EdgeS005G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P00.a.hi = N3.frac (-1205711988641) (1099511627776) := by simp only [q11EdgeS005G036082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1205711988641 : Int) * 1099511627776 = (-1205711988641 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P00AtanValue.hi = q11EdgeS005G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P00_exact : edge (q11EdgeS005G036082X - pinnedEdge 0) q11EdgeS005G036082Y = q11EdgeS005G036082P00 := by
  rw [q11EdgeS005G036082P00U_exact]
  exact q11EdgeS005G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
