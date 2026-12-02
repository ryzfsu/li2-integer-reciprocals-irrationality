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

def q11EdgeS005G036082P06U : Rat := ((-768477739822293013693071 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082P06LogArgument : Rat := ((608236921259839823136886686961371051106193411041 : Rat) / 461365668752683275891641698903748484426025000000)
def q11EdgeS005G036082P06AtanArgument : Rat := ((-768477739822293013693071 : Rat) / 132961966958450000000000)
theorem q11EdgeS005G036082P06U_exact : q11EdgeS005G036082X - pinnedEdge 6 = q11EdgeS005G036082P06U := by
  have hBridge1 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-89238703287522527088071 : Int) * 32 - (32 : Int) * 679239036534770486605000) * (679239036534770486605000 : Int) = (-768477739822293013693071 : Int) * 679239036534770486605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082X - pinnedEdge 6) = N3.frac (-768477739822293013693071) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082P06U = N3.frac (-768477739822293013693071) (679239036534770486605000) := by simp only [q11EdgeS005G036082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-768477739822293013693071 : Int) * 679239036534770486605000 = (-768477739822293013693071 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G036082X - pinnedEdge 6) = q11EdgeS005G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G036082P06LogArgument_exact : q11EdgeS005G036082P06U ^ 2 + q11EdgeS005G036082Y ^ 2 = q11EdgeS005G036082P06LogArgument := by
  have hBridge1 : q11EdgeS005G036082P06U = N3.frac (-768477739822293013693071) (679239036534770486605000) := by simp only [q11EdgeS005G036082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-768477739822293013693071 : Int) * (-768477739822293013693071 : Int) * (461365668752683275891641698903748484426025000000 : Int) = (590558036602379873592860284461371051106193411041 : Int) * 679239036534770486605000 * 679239036534770486605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06U * q11EdgeS005G036082P06U) = N3.frac (590558036602379873592860284461371051106193411041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06U ^ 2) = (q11EdgeS005G036082P06U * q11EdgeS005G036082P06U) := pow_two q11EdgeS005G036082P06U
  have hBridge8 : (q11EdgeS005G036082P06U ^ 2) = N3.frac (590558036602379873592860284461371051106193411041) (461365668752683275891641698903748484426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((590558036602379873592860284461371051106193411041 : Int) * 18454626750107331035665667956149939377041 + (707155386298397981761056100000000000000 : Int) * 461365668752683275891641698903748484426025000000) * (461365668752683275891641698903748484426025000000 : Int) = (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 * 18454626750107331035665667956149939377041 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G036082P06U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G036082P06LogArgument = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 = (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G036082P06U ^ 2) + (q11EdgeS005G036082Y ^ 2)) = q11EdgeS005G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G036082P06AtanArgument_exact : q11EdgeS005G036082P06U / q11EdgeS005G036082Y = q11EdgeS005G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G036082P06U = N3.frac (-768477739822293013693071) (679239036534770486605000) := by simp only [q11EdgeS005G036082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (26592393391690000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-768477739822293013693071 : Int) * 135847807306954097321 * (132961966958450000000000 : Int) = (-768477739822293013693071 : Int) * 679239036534770486605000 * (26592393391690000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06U / q11EdgeS005G036082Y) = N3.frac (-768477739822293013693071) (132961966958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G036082P06AtanArgument = N3.frac (-768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-768477739822293013693071 : Int) * 132961966958450000000000 = (-768477739822293013693071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P06U / q11EdgeS005G036082Y) = q11EdgeS005G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G036082P06LogK : Int := 0
def q11EdgeS005G036082P06LogDown : Rat := ((1449530410825 : Rat) / 1099511627776)
def q11EdgeS005G036082P06LogUp : Rat := ((724765205413 : Rat) / 549755813888)
def q11EdgeS005G036082P06LogY : Rat := ((350018783049 : Rat) / 2549042038601)
theorem q11EdgeS005G036082P06LogK_exact : logRed q11EdgeS005G036082P06LogArgument = q11EdgeS005G036082P06LogK := by
  have hBridge1 : q11EdgeS005G036082P06LogArgument = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461365668752683275891641698903748484426025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (193932129612642893270801001037070125263679766561 : Int) * 608236921259839823136886686961371051106193411041 + (-255668528106691937591102632679633496405926625568 : Int) * 461365668752683275891641698903748484426025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G036082P06LogArgument.num = (608236921259839823136886686961371051106193411041 : Int) ∧ q11EdgeS005G036082P06LogArgument.den = (461365668752683275891641698903748484426025000000 : Nat) := N3.canonical hInt2 (193932129612642893270801001037070125263679766561) (-255668528106691937591102632679633496405926625568) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 158 ≤ 608236921259839823136886686961371051106193411041 := by decide +kernel
  have hInt6 : (608236921259839823136886686961371051106193411041 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 608236921259839823136886686961371051106193411041 = 158 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 158 ≤ 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hInt9 : (461365668752683275891641698903748484426025000000 : Nat) < 2 ^ (158 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 461365668752683275891641698903748484426025000000 = 158 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (608236921259839823136886686961371051106193411041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P06LogArgument / pow2z (0 : Int)) = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (608236921259839823136886686961371051106193411041 : Int) * 3 ≤ (4 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G036082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 461365668752683275891641698903748484426025000000 ≤ (608236921259839823136886686961371051106193411041 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G036082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (158 : Int) - 158 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G036082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 608236921259839823136886686961371051106193411041 : Int) - (Nat.log2 461365668752683275891641698903748484426025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G036082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G036082P06LogDown_exact : rdn (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK) = q11EdgeS005G036082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogArgument = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (608236921259839823136886686961371051106193411041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK) = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (461365668752683275891641698903748484426025000000 : Nat) := by decide +kernel
  have hInt17 : (1449530410825 : Int) * 461365668752683275891641698903748484426025000000 ≤ (608236921259839823136886686961371051106193411041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (608236921259839823136886686961371051106193411041 : Int) * 1099511627776 < ((1449530410825 : Int)+1) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK)) = N3.frac (1449530410825) 1099511627776 := root129_rdn_cert (1449530410825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P06LogDown = N3.frac (1449530410825) (1099511627776) := by simp only [q11EdgeS005G036082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1449530410825 : Int) * 1099511627776 = (1449530410825 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK)) = q11EdgeS005G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P06LogUp_exact : rup (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK) = q11EdgeS005G036082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G036082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G036082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogArgument = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (461365668752683275891641698903748484426025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (608236921259839823136886686961371051106193411041 : Int) * 1 * (461365668752683275891641698903748484426025000000 : Int) = (608236921259839823136886686961371051106193411041 : Int) * 461365668752683275891641698903748484426025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK) = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (461365668752683275891641698903748484426025000000 : Nat) := by decide +kernel
  have hInt17 : ((1449530410826 : Int)-1) * 461365668752683275891641698903748484426025000000 < (608236921259839823136886686961371051106193411041 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (608236921259839823136886686961371051106193411041 : Int) * 1099511627776 ≤ (1449530410826 : Int) * 461365668752683275891641698903748484426025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK)) = N3.frac (1449530410826) 1099511627776 := root129_rup_cert (1449530410826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G036082P06LogUp = N3.frac (724765205413) (549755813888) := by simp only [q11EdgeS005G036082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1449530410826 : Int) * 549755813888 = (724765205413 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G036082P06LogArgument / pow2z q11EdgeS005G036082P06LogK)) = q11EdgeS005G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G036082P06LogY_exact : logCoordinate q11EdgeS005G036082P06LogDown = q11EdgeS005G036082P06LogY := by
  have hBridge1 : q11EdgeS005G036082P06LogDown = N3.frac (1449530410825) (1099511627776) := by simp only [q11EdgeS005G036082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1449530410825 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (350018783049 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G036082P06LogDown - (1 : Rat)) = N3.frac (350018783049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1449530410825 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2549042038601 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G036082P06LogDown + (1 : Rat)) = N3.frac (2549042038601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (350018783049 : Int) * 1099511627776 * (2549042038601 : Int) = (350018783049 : Int) * 1099511627776 * (2549042038601 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G036082P06LogDown - (1 : Rat)) / (q11EdgeS005G036082P06LogDown + (1 : Rat))) = N3.frac (350018783049) (2549042038601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G036082P06LogDown = ((q11EdgeS005G036082P06LogDown - (1 : Rat)) / (q11EdgeS005G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G036082P06LogDown = N3.frac (350018783049) (2549042038601) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (350018783049 : Int) * 2549042038601 = (350018783049 : Int) * 2549042038601 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G036082P06LogDown = q11EdgeS005G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G036082P06LogH0 : Rat := ((4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412 : Rat) / 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385)
def q11EdgeS005G036082P06LogH1 : Rat := ((694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681 : Rat) / 2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155)
def q11EdgeS005G036082P06LogH2 : Rat := ((21411576975690809343209200279657833585863421814453168221991925884904587521632 : Rat) / 105614298019012197242953430781445103527145609355790300144732109584502828166385)
def q11EdgeS005G036082P06LogH3 : Rat := ((471324711598222347915216894641878337902173632613271 : Rat) / 3250863367747496776675769435060621422884621757408877)
def q11EdgeS005G036082P06LogH4 : Rat := ((72576386796490488082036820 : Rat) / 643263916140959055429682899)
def q11EdgeS005G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P06LogP1 : Rat := ((122513148487102929736401 : Rat) / 6497615314555141974037201)
def q11EdgeS005G036082P06LogP2 : Rat := ((15009471552222930881327857558481209579344432801 : Rat) / 42219004775941516580204797857930148349150931914401)
def q11EdgeS005G036082P06LogP3 : Rat := ((1838857616990435226940846203372996434384943850209619880649593788089201 : Rat) / 274322851997434278553125794237519749421157426898156623752550933985721631601)
def q11EdgeS005G036082P06LogP4 : Rat := ((225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601 : Rat) / 1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801)
def q11EdgeS005G036082P06LogP5 : Rat := ((27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001 : Rat) / 11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001)
def q11EdgeS005G036082P06LogP6 : Rat := ((3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401 : Rat) / 75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201)
theorem q11EdgeS005G036082P06LogH6_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 6 0 = q11EdgeS005G036082P06LogH6 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G036082P06LogH5_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 5 1 = q11EdgeS005G036082P06LogH5 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6497615314555141974037201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH6)) = q11EdgeS005G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 5 0 q11EdgeS005G036082P06LogH6 q11EdgeS005G036082P06LogH5 q11EdgeS005G036082P06LogH6_exact hBridge32
theorem q11EdgeS005G036082P06LogH4_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 4 2 = q11EdgeS005G036082P06LogH4 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH4 = N3.frac (72576386796490488082036820) (643263916140959055429682899) := by simp only [q11EdgeS005G036082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71473768460106561714409211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (1 : Int) * (71473768460106561714409211 : Int) = (122513148487102929736401 : Int) * 6497615314555141974037201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH5) = N3.frac (122513148487102929736401) (71473768460106561714409211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71473768460106561714409211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (643263916140959055429682899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71473768460106561714409211 + (122513148487102929736401 : Int) * 9) * (643263916140959055429682899 : Int) = (72576386796490488082036820 : Int) * 9 * 71473768460106561714409211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH5)) = N3.frac (72576386796490488082036820) (643263916140959055429682899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (643263916140959055429682899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (643263916140959055429682899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72576386796490488082036820 : Int) * 643263916140959055429682899 = (72576386796490488082036820 : Int) * 643263916140959055429682899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH5)) = q11EdgeS005G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 4 1 q11EdgeS005G036082P06LogH5 q11EdgeS005G036082P06LogH4 q11EdgeS005G036082P06LogH5_exact hBridge32
theorem q11EdgeS005G036082P06LogH3_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 3 3 = q11EdgeS005G036082P06LogH3 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH3 = N3.frac (471324711598222347915216894641878337902173632613271) (3250863367747496776675769435060621422884621757408877) := by simp only [q11EdgeS005G036082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH4 = N3.frac (72576386796490488082036820) (643263916140959055429682899) := by simp only [q11EdgeS005G036082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (643263916140959055429682899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (464409052535356682382252776437231631840660251058411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (72576386796490488082036820 : Int) * (464409052535356682382252776437231631840660251058411 : Int) = (987951294695095076137731172092386580216197364980 : Int) * 6497615314555141974037201 * 643263916140959055429682899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH4) = N3.frac (987951294695095076137731172092386580216197364980) (464409052535356682382252776437231631840660251058411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (464409052535356682382252776437231631840660251058411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3250863367747496776675769435060621422884621757408877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 464409052535356682382252776437231631840660251058411 + (987951294695095076137731172092386580216197364980 : Int) * 7) * (3250863367747496776675769435060621422884621757408877 : Int) = (471324711598222347915216894641878337902173632613271 : Int) * 7 * 464409052535356682382252776437231631840660251058411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH4)) = N3.frac (471324711598222347915216894641878337902173632613271) (3250863367747496776675769435060621422884621757408877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3250863367747496776675769435060621422884621757408877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3250863367747496776675769435060621422884621757408877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (471324711598222347915216894641878337902173632613271 : Int) * 3250863367747496776675769435060621422884621757408877 = (471324711598222347915216894641878337902173632613271 : Int) * 3250863367747496776675769435060621422884621757408877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH4)) = q11EdgeS005G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 3 2 q11EdgeS005G036082P06LogH4 q11EdgeS005G036082P06LogH3 q11EdgeS005G036082P06LogH4_exact hBridge32
theorem q11EdgeS005G036082P06LogH2_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 2 4 = q11EdgeS005G036082P06LogH2 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH2 = N3.frac (21411576975690809343209200279657833585863421814453168221991925884904587521632) (105614298019012197242953430781445103527145609355790300144732109584502828166385) := by simp only [q11EdgeS005G036082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH3 = N3.frac (471324711598222347915216894641878337902173632613271) (3250863367747496776675769435060621422884621757408877) := by simp only [q11EdgeS005G036082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3250863367747496776675769435060621422884621757408877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21122859603802439448590686156289020705429121871158060028946421916900565633277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (471324711598222347915216894641878337902173632613271 : Int) * (21122859603802439448590686156289020705429121871158060028946421916900565633277 : Int) = (57743474377673978923702824673762576086859988659021638609100793600804377671 : Int) * 6497615314555141974037201 * 3250863367747496776675769435060621422884621757408877 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH3) = N3.frac (57743474377673978923702824673762576086859988659021638609100793600804377671) (21122859603802439448590686156289020705429121871158060028946421916900565633277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21122859603802439448590686156289020705429121871158060028946421916900565633277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (105614298019012197242953430781445103527145609355790300144732109584502828166385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21122859603802439448590686156289020705429121871158060028946421916900565633277 + (57743474377673978923702824673762576086859988659021638609100793600804377671 : Int) * 5) * (105614298019012197242953430781445103527145609355790300144732109584502828166385 : Int) = (21411576975690809343209200279657833585863421814453168221991925884904587521632 : Int) * 5 * 21122859603802439448590686156289020705429121871158060028946421916900565633277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH3)) = N3.frac (21411576975690809343209200279657833585863421814453168221991925884904587521632) (105614298019012197242953430781445103527145609355790300144732109584502828166385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105614298019012197242953430781445103527145609355790300144732109584502828166385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105614298019012197242953430781445103527145609355790300144732109584502828166385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21411576975690809343209200279657833585863421814453168221991925884904587521632 : Int) * 105614298019012197242953430781445103527145609355790300144732109584502828166385 = (21411576975690809343209200279657833585863421814453168221991925884904587521632 : Int) * 105614298019012197242953430781445103527145609355790300144732109584502828166385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH3)) = q11EdgeS005G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 2 3 q11EdgeS005G036082P06LogH3 q11EdgeS005G036082P06LogH2 q11EdgeS005G036082P06LogH3_exact hBridge32
theorem q11EdgeS005G036082P06LogH1_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 1 5 = q11EdgeS005G036082P06LogH1 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH1 = N3.frac (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681) (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155) := by simp only [q11EdgeS005G036082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH2 = N3.frac (21411576975690809343209200279657833585863421814453168221991925884904587521632) (105614298019012197242953430781445103527145609355790300144732109584502828166385) := by simp only [q11EdgeS005G036082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (105614298019012197242953430781445103527145609355790300144732109584502828166385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (21411576975690809343209200279657833585863421814453168221991925884904587521632 : Int) * (686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385 : Int) = (2623199709365842402439833274756816962581804257149483607695836132589463541647672098429421215645326432 : Int) * 6497615314555141974037201 * 105614298019012197242953430781445103527145609355790300144732109584502828166385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH2) = N3.frac (2623199709365842402439833274756816962581804257149483607695836132589463541647672098429421215645326432) (686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385 + (2623199709365842402439833274756816962581804257149483607695836132589463541647672098429421215645326432 : Int) * 3) * (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 : Int) = (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681 : Int) * 3 * 686241080244324445847430468642492489632015633981239244252587411029835577341823115065412859054607688385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH2)) = N3.frac (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681) (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681 : Int) * 2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 = (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681 : Int) * 2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH2)) = q11EdgeS005G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 1 4 q11EdgeS005G036082P06LogH2 q11EdgeS005G036082P06LogH1 q11EdgeS005G036082P06LogH2_exact hBridge32
theorem q11EdgeS005G036082P06LogH0_exact : hsum (q11EdgeS005G036082P06LogY ^ 2) 0 6 = q11EdgeS005G036082P06LogH0 := by
  have hBridge1 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge6 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge8 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G036082P06LogH0 = N3.frac (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412) (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385) := by simp only [q11EdgeS005G036082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G036082P06LogH1 = N3.frac (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681) (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155) := by simp only [q11EdgeS005G036082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (122513148487102929736401 : Int) * (694110679372421973054749968466762940519761046752687695075674919427603967966766131360701122701543667681 : Int) * (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) = (28345894909479141928979672763074187198373827016722677133205900695689407153115553574273988295930399149575716865119065357652027 : Int) * 6497615314555141974037201 * 2058723240732973337542291405927477468896046901943717732757762233089506732025469345196238577163823065155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH1) = N3.frac (28345894909479141928979672763074187198373827016722677133205900695689407153115553574273988295930399149575716865119065357652027) (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 + (28345894909479141928979672763074187198373827016722677133205900695689407153115553574273988295930399149575716865119065357652027 : Int) * 1) * (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) = (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412 : Int) * 1 * 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH1)) = N3.frac (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412) (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412 : Int) * 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 = (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412 : Int) * 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G036082P06LogY ^ 2) * q11EdgeS005G036082P06LogH1)) = q11EdgeS005G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 0 5 q11EdgeS005G036082P06LogH1 q11EdgeS005G036082P06LogH0 q11EdgeS005G036082P06LogH1_exact hBridge32
theorem q11EdgeS005G036082P06LogP0_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P06LogP0 := by
  have hBridge1 : q11EdgeS005G036082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G036082P06LogP1_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P06LogP1 := by
  have hBridge1 : q11EdgeS005G036082P06LogP1 = N3.frac (122513148487102929736401) (6497615314555141974037201) := by simp only [q11EdgeS005G036082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (122513148487102929736401 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 1 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP0 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122513148487102929736401 : Int) * 6497615314555141974037201 = (122513148487102929736401 : Int) * 6497615314555141974037201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP0 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 0 q11EdgeS005G036082P06LogP0 q11EdgeS005G036082P06LogP1 q11EdgeS005G036082P06LogP0_exact hBridge19
theorem q11EdgeS005G036082P06LogP2_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P06LogP2 := by
  have hBridge1 : q11EdgeS005G036082P06LogP2 = N3.frac (15009471552222930881327857558481209579344432801) (42219004775941516580204797857930148349150931914401) := by simp only [q11EdgeS005G036082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP1 = N3.frac (122513148487102929736401) (6497615314555141974037201) := by simp only [q11EdgeS005G036082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42219004775941516580204797857930148349150931914401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122513148487102929736401 : Int) * (122513148487102929736401 : Int) * (42219004775941516580204797857930148349150931914401 : Int) = (15009471552222930881327857558481209579344432801 : Int) * 6497615314555141974037201 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP1 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (15009471552222930881327857558481209579344432801) (42219004775941516580204797857930148349150931914401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42219004775941516580204797857930148349150931914401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42219004775941516580204797857930148349150931914401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15009471552222930881327857558481209579344432801 : Int) * 42219004775941516580204797857930148349150931914401 = (15009471552222930881327857558481209579344432801 : Int) * 42219004775941516580204797857930148349150931914401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP1 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 1 q11EdgeS005G036082P06LogP1 q11EdgeS005G036082P06LogP2 q11EdgeS005G036082P06LogP1_exact hBridge19
theorem q11EdgeS005G036082P06LogP3_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P06LogP3 := by
  have hBridge1 : q11EdgeS005G036082P06LogP3 = N3.frac (1838857616990435226940846203372996434384943850209619880649593788089201) (274322851997434278553125794237519749421157426898156623752550933985721631601) := by simp only [q11EdgeS005G036082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP2 = N3.frac (15009471552222930881327857558481209579344432801) (42219004775941516580204797857930148349150931914401) := by simp only [q11EdgeS005G036082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (42219004775941516580204797857930148349150931914401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (274322851997434278553125794237519749421157426898156623752550933985721631601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15009471552222930881327857558481209579344432801 : Int) * (122513148487102929736401 : Int) * (274322851997434278553125794237519749421157426898156623752550933985721631601 : Int) = (1838857616990435226940846203372996434384943850209619880649593788089201 : Int) * 42219004775941516580204797857930148349150931914401 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP2 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (1838857616990435226940846203372996434384943850209619880649593788089201) (274322851997434278553125794237519749421157426898156623752550933985721631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (274322851997434278553125794237519749421157426898156623752550933985721631601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (274322851997434278553125794237519749421157426898156623752550933985721631601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1838857616990435226940846203372996434384943850209619880649593788089201 : Int) * 274322851997434278553125794237519749421157426898156623752550933985721631601 = (1838857616990435226940846203372996434384943850209619880649593788089201 : Int) * 274322851997434278553125794237519749421157426898156623752550933985721631601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP2 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 2 q11EdgeS005G036082P06LogP2 q11EdgeS005G036082P06LogP3 q11EdgeS005G036082P06LogP2_exact hBridge19
theorem q11EdgeS005G036082P06LogP4_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P06LogP4 := by
  have hBridge1 : q11EdgeS005G036082P06LogP4 = N3.frac (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601) (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801) := by simp only [q11EdgeS005G036082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP3 = N3.frac (1838857616990435226940846203372996434384943850209619880649593788089201) (274322851997434278553125794237519749421157426898156623752550933985721631601) := by simp only [q11EdgeS005G036082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (274322851997434278553125794237519749421157426898156623752550933985721631601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1838857616990435226940846203372996434384943850209619880649593788089201 : Int) * (122513148487102929736401 : Int) * (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 : Int) = (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601 : Int) * 274322851997434278553125794237519749421157426898156623752550933985721631601 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP3 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601) (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601 : Int) * 1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 = (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601 : Int) * 1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP3 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 3 q11EdgeS005G036082P06LogP3 q11EdgeS005G036082P06LogP4 q11EdgeS005G036082P06LogP3_exact hBridge19
theorem q11EdgeS005G036082P06LogP5_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P06LogP5 := by
  have hBridge1 : q11EdgeS005G036082P06LogP5 = N3.frac (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001) (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001) := by simp only [q11EdgeS005G036082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP4 = N3.frac (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601) (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801) := by simp only [q11EdgeS005G036082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (225284236276989438146755230196113398325257242597961401676916163979314765883444635512404705601 : Int) * (122513148487102929736401 : Int) * (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 : Int) = (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001 : Int) * 1782444364270972586616702515954525947096144503847374660396330937739832668420319779390682750791188801 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP4 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001) (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001 : Int) * 11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 = (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001 : Int) * 11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP4 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 4 q11EdgeS005G036082P06LogP4 q11EdgeS005G036082P06LogP5 q11EdgeS005G036082P06LogP4_exact hBridge19
theorem q11EdgeS005G036082P06LogP6_exact : (q11EdgeS005G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P06LogP6 := by
  have hBridge1 : q11EdgeS005G036082P06LogP6 = N3.frac (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401) (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201) := by simp only [q11EdgeS005G036082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G036082P06LogP5 = N3.frac (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001) (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001) := by simp only [q11EdgeS005G036082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge8 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge10 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge9.trans hBridge8
  have hInt11 : (11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27600281090806387544059416738750613509109971712500549889979805073342808169315061325643821011956002915600142938282001 : Int) * (122513148487102929736401 : Int) * (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 : Int) = (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401 : Int) * 11581637798629575607467749221277983788734752337356831059499755045847942258000919700537405129596566425237981915806016188586001 * 6497615314555141974037201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G036082P06LogP5 * (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401) (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401 : Int) * 75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 = (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401 : Int) * 75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G036082P06LogP5 * (q11EdgeS005G036082P06LogY ^ 2)) = q11EdgeS005G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06LogY ^ 2) 5 q11EdgeS005G036082P06LogP5 q11EdgeS005G036082P06LogP6 q11EdgeS005G036082P06LogP5_exact hBridge19
def q11EdgeS005G036082P06LogPositive : QI := ⟨((303875924021 : Rat) / 1099511627776), ((303875924051 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P06LogPositive_exact : logPos q11EdgeS005G036082P06LogArgument q11EdgeS005G036082P06LogK = q11EdgeS005G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G036082P06LogArgument q11EdgeS005G036082P06LogK q11EdgeS005G036082P06LogDown q11EdgeS005G036082P06LogUp q11EdgeS005G036082P06LogY q11EdgeS005G036082P06LogH0 q11EdgeS005G036082P06LogP6 q11EdgeS005G036082P06LogPositive
    q11EdgeS005G036082P06LogDown_exact q11EdgeS005G036082P06LogUp_exact q11EdgeS005G036082P06LogY_exact q11EdgeS005G036082P06LogH0_exact q11EdgeS005G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06LogDown = N3.frac (1449530410825) (1099511627776) := by simp only [q11EdgeS005G036082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P06LogUp = N3.frac (724765205413) (549755813888) := by simp only [q11EdgeS005G036082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P06LogY = N3.frac (350018783049) (2549042038601) := by simp only [q11EdgeS005G036082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G036082P06LogH0 = N3.frac (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412) (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385) := by simp only [q11EdgeS005G036082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P06LogP6 = N3.frac (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401) (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201) := by simp only [q11EdgeS005G036082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1449530410825 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2549042038601 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2549042038601 ≤ (350018783049 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G036082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (350018783049 : Int) * (4487276447381865750804063122955097945861253476899102635040611593347147176483469638281174963190608472866198754450435297963262412 : Int) * (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) = (1570631041317040732287530867541321839680955628185943938477064054596049319308640474056317084701824147898455225039300935781414817758084454188 : Int) * 2549042038601 * 4458930552472386608875083450192023758662879649882379957907405692651457769330354084706900974894678073716623037585316232605610385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0) = N3.frac (1570631041317040732287530867541321839680955628185943938477064054596049319308640474056317084701824147898455225039300935781414817758084454188) (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1570631041317040732287530867541321839680955628185943938477064054596049319308640474056317084701824147898455225039300935781414817758084454188 : Int) * (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) = (3141262082634081464575061735082643679361911256371887876954128109192098638617280948112634169403648295796910450078601871562829635516168908376 : Int) * 1 * 11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) = N3.frac (3141262082634081464575061735082643679361911256371887876954128109192098638617280948112634169403648295796910450078601871562829635516168908376) (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (191823129681269361671781846460145932306362735068037955293477006318588536744421479827289360911596654917166212964652195041383342103662163190523927091917947379381801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (350018783049 : Int) * (3381397335563742177410688783879604285242339499356519261740735620538506553588265282990889213150784055628300296965679575355837774974732818401 : Int) * (191823129681269361671781846460145932306362735068037955293477006318588536744421479827289360911596654917166212964652195041383342103662163190523927091917947379381801 : Int) = (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 2549042038601 * 75253027128006231950518385706546116402937297933206011424602560223607578671887452428701374756200520804706203107751088008390443896876802472137561823201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) = N3.frac (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649) (191823129681269361671781846460145932306362735068037955293477006318588536744421479827289360911596654917166212964652195041383342103662163190523927091917947379381801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2549042038601 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (350018783049 : Int) * (350018783049 : Int) * (6497615314555141974037201 : Int) = (122513148487102929736401 : Int) * 2549042038601 * 2549042038601 := by decide +kernel
  have hBridge36 : (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) = N3.frac (122513148487102929736401) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G036082P06LogY ^ 2) = (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogY) := pow_two q11EdgeS005G036082P06LogY
  have hBridge38 : (q11EdgeS005G036082P06LogY ^ 2) = N3.frac (122513148487102929736401) (6497615314555141974037201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6497615314555141974037201 - (122513148487102929736401 : Int) * 1) * (6497615314555141974037201 : Int) = (6375102166068039044300800 : Int) * 1 * 6497615314555141974037201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2)) = N3.frac (6375102166068039044300800) (6497615314555141974037201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (191823129681269361671781846460145932306362735068037955293477006318588536744421479827289360911596654917166212964652195041383342103662163190523927091917947379381801 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6497615314555141974037201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (188206286511551620955392561303257117391882244817708016935844688993283234960242351669910597616108619992708134319423782387832746585113627079393036241677709003980800 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6375102166068039044300800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 6497615314555141974037201 * (188206286511551620955392561303257117391882244817708016935844688993283234960242351669910597616108619992708134319423782387832746585113627079393036241677709003980800 : Int) = (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 191823129681269361671781846460145932306362735068037955293477006318588536744421479827289360911596654917166212964652195041383342103662163190523927091917947379381801 * (6375102166068039044300800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))) = N3.frac (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649) (188206286511551620955392561303257117391882244817708016935844688993283234960242351669910597616108619992708134319423782387832746585113627079393036241677709003980800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (188206286511551620955392561303257117391882244817708016935844688993283234960242351669910597616108619992708134319423782387832746585113627079393036241677709003980800 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * (94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 : Int) = (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 1 * 188206286511551620955392561303257117391882244817708016935844688993283234960242351669910597616108619992708134319423782387832746585113627079393036241677709003980800 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2)))) = N3.frac (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649) (94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G036082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G036082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G036082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((724765205413 : Int) * 1099511627776 - (1449530410825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1449530410825 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1449530410825 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1449530410825 : Int) = (1 : Int) * 1099511627776 * (1449530410825 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) / q11EdgeS005G036082P06LogDown) = N3.frac (1) (1449530410825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((3141262082634081464575061735082643679361911256371887876954128109192098638617280948112634169403648295796910450078601871562829635516168908376 : Int) * 94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 - (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385) * (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) = (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301 : Int) * 11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 * 94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) = N3.frac (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301) (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G036082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301 : Int) * 1 + (0 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) * (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) = (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogK : Rat) * L2.lo)) = N3.frac (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301) (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((3141262082634081464575061735082643679361911256371887876954128109192098638617280948112634169403648295796910450078601871562829635516168908376 : Int) * 94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 + (1183552580399152125305682746018412860852209141614472790579020187250933913930875718559446641341418602091210389028252472285325429134519887820639934084649 : Int) * 11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385) * (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) = (286083810115703824102014843035979919928295582258595584793871324369109863815837969572005236524380834786717478118989001053661026824417266764925159849565471277552579 : Int) * 11366001425454495562246755957231472886691853176641298937773957976791424357288305790710446298618564518292236544507915534024262201810336471385 * 94103143255775810477696280651628558695941122408854008467922344496641617480121175834955298808054309996354067159711891193916373292556813539696518120838854501990400 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) = N3.frac (286083810115703824102014843035979919928295582258595584793871324369109863815837969572005236524380834786717478118989001053661026824417266764925159849565471277552579) (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1449530410825 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((286083810115703824102014843035979919928295582258595584793871324369109863815837969572005236524380834786717478118989001053661026824417266764925159849565471277552579 : Int) * 1449530410825 + (1 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) * (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) = (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 * 1449530410825 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) / q11EdgeS005G036082P06LogDown)) = N3.frac (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851) (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G036082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851 : Int) * 1 + (0 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) * (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Int) = (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) / q11EdgeS005G036082P06LogDown)) + ((q11EdgeS005G036082P06LogK : Rat) * L2.hi)) = N3.frac (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851) (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Nat) := by decide +kernel
  have hInt113 : (303875924021 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 ≤ (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (286083810089665667333233496279254899515890499319846983678352922976371419696317423465525970716073008677206268872982372495039472434140107323965722317511392727690301 : Int) * 1099511627776 < ((303875924021 : Int)+1) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogK : Rat) * L2.lo))) = N3.frac (303875924021) 1099511627776 := root129_rdn_cert (303875924021 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 : Nat) := by decide +kernel
  have hInt117 : ((303875924051 : Int)-1) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 < (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (286083810116417941286506603535194942726827639503856417313526574143712084631209635779132073079196451334676422807768428158273342920516222927518869156289744500134851 : Int) * 1099511627776 ≤ (303875924051 : Int) * 1035134575813533915254659087167914145655352346497394093147145789463057792281332934184508286888597409959894738756830803133080106218124948936661699329227399521894400 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) / q11EdgeS005G036082P06LogDown)) + ((q11EdgeS005G036082P06LogK : Rat) * L2.hi))) = N3.frac (303875924051) 1099511627776 := root129_rup_cert (303875924051 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G036082P06LogPositive.lo = N3.frac (303875924021) (1099511627776) := by simp only [q11EdgeS005G036082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G036082P06LogPositive.hi = N3.frac (303875924051) (1099511627776) := by simp only [q11EdgeS005G036082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (303875924021 : Int) * 1099511627776 = (303875924021 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogK : Rat) * L2.lo))) = q11EdgeS005G036082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (303875924051 : Int) * 1099511627776 = (303875924051 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G036082P06LogY * q11EdgeS005G036082P06LogP6) / ((1 : Rat) - (q11EdgeS005G036082P06LogY ^ 2))))) + ((q11EdgeS005G036082P06LogUp - q11EdgeS005G036082P06LogDown) / q11EdgeS005G036082P06LogDown)) + ((q11EdgeS005G036082P06LogK : Rat) * L2.hi))) = q11EdgeS005G036082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G036082P06LogValue : QI := ⟨((303875924021 : Rat) / 1099511627776), ((303875924051 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G036082P06LogValue_exact : logI q11EdgeS005G036082P06LogArgument = q11EdgeS005G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G036082P06LogArgument q11EdgeS005G036082P06LogK q11EdgeS005G036082P06LogPositive q11EdgeS005G036082P06LogValue q11EdgeS005G036082P06LogK_exact q11EdgeS005G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06LogArgument = N3.frac (608236921259839823136886686961371051106193411041) (461365668752683275891641698903748484426025000000) := by simp only [q11EdgeS005G036082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (461365668752683275891641698903748484426025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 461365668752683275891641698903748484426025000000 < (608236921259839823136886686961371051106193411041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P06LogPositive.lo = N3.frac (303875924021) (1099511627776) := by simp only [q11EdgeS005G036082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G036082P06LogPositive.hi = N3.frac (303875924051) (1099511627776) := by simp only [q11EdgeS005G036082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G036082P06LogValue.lo = N3.frac (303875924021) (1099511627776) := by simp only [q11EdgeS005G036082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G036082P06LogValue.hi = N3.frac (303875924051) (1099511627776) := by simp only [q11EdgeS005G036082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (303875924021 : Int) * 1099511627776 = (303875924021 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G036082P06LogPositive.lo = q11EdgeS005G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (303875924051 : Int) * 1099511627776 = (303875924051 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G036082P06LogPositive.hi = q11EdgeS005G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G036082P06AtanMagnitude : Rat := ((768477739822293013693071 : Rat) / 132961966958450000000000)
def q11EdgeS005G036082P06AtanReduced : Rat := ((132961966958450000000000 : Rat) / 768477739822293013693071)
def q11EdgeS005G036082P06AtanRatio : Rat := ((-236629871988493013693071 : Rat) / 3206872926247622054772284)
def q11EdgeS005G036082P06AtanDown : Rat := ((-81131152283 : Rat) / 1099511627776)
def q11EdgeS005G036082P06AtanUp : Rat := ((-40565576141 : Rat) / 549755813888)
def q11EdgeS005G036082P06AtanIndex : Nat := 1
theorem q11EdgeS005G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G036082P06AtanArgument = q11EdgeS005G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G036082P06AtanArgument = N3.frac (-768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-768477739822293013693071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G036082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G036082P06AtanArgument) = N3.frac (768477739822293013693071) (132961966958450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-768477739822293013693071) (132961966958450000000000))
  have hBridge8 : q11EdgeS005G036082P06AtanMagnitude = N3.frac (768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (768477739822293013693071 : Int) * 132961966958450000000000 = (768477739822293013693071 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G036082P06AtanArgument) = q11EdgeS005G036082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G036082P06AtanMagnitude = q11EdgeS005G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G036082P06AtanMagnitude = N3.frac (768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 132961966958450000000000 < (768477739822293013693071 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (132961966958450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 132961966958450000000000 * (768477739822293013693071 : Int) = (132961966958450000000000 : Int) * 1 * (768477739822293013693071 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G036082P06AtanMagnitude) = N3.frac (132961966958450000000000) (768477739822293013693071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G036082P06AtanReduced = N3.frac (132961966958450000000000) (768477739822293013693071) := by simp only [q11EdgeS005G036082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (132961966958450000000000 : Int) * 768477739822293013693071 = (132961966958450000000000 : Int) * 768477739822293013693071 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G036082P06AtanMagnitude) = q11EdgeS005G036082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G036082P06AtanIndex_exact : atIdx q11EdgeS005G036082P06AtanReduced = q11EdgeS005G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G036082P06AtanReduced = N3.frac (132961966958450000000000) (768477739822293013693071) := by simp only [q11EdgeS005G036082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (768477739822293013693071 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 768477739822293013693071 ≤ (132961966958450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G036082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (768477739822293013693071 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (132961966958450000000000 : Int) * 8 < (3 : Int) * 768477739822293013693071 := by decide +kernel
  have hBridge25 : q11EdgeS005G036082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G036082P06AtanIndex]
theorem q11EdgeS005G036082P06AtanRatio_exact : (q11EdgeS005G036082P06AtanReduced - (q11EdgeS005G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G036082P06AtanReduced * ((q11EdgeS005G036082P06AtanIndex : Rat) / 4)) = q11EdgeS005G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G036082P06AtanReduced = N3.frac (132961966958450000000000) (768477739822293013693071) := by simp only [q11EdgeS005G036082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G036082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G036082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G036082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3073910959289172054772284 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((132961966958450000000000 : Int) * 4 - (1 : Int) * 768477739822293013693071) * (3073910959289172054772284 : Int) = (-236629871988493013693071 : Int) * 768477739822293013693071 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G036082P06AtanReduced - ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-236629871988493013693071) (3073910959289172054772284) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132961966958450000000000 : Int) * (1 : Int) * (768477739822293013693071 : Int) = (33240491739612500000000 : Int) * 768477739822293013693071 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G036082P06AtanReduced * ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (33240491739612500000000) (768477739822293013693071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 768477739822293013693071 + (33240491739612500000000 : Int) * 1) * (768477739822293013693071 : Int) = (801718231561905513693071 : Int) * 1 * 768477739822293013693071 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G036082P06AtanReduced * ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (801718231561905513693071) (768477739822293013693071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3073910959289172054772284 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (768477739822293013693071 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3206872926247622054772284 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (801718231561905513693071 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-236629871988493013693071 : Int) * 768477739822293013693071 * (3206872926247622054772284 : Int) = (-236629871988493013693071 : Int) * 3073910959289172054772284 * (801718231561905513693071 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G036082P06AtanReduced - ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P06AtanReduced * ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-236629871988493013693071) (3206872926247622054772284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G036082P06AtanRatio = N3.frac (-236629871988493013693071) (3206872926247622054772284) := by simp only [q11EdgeS005G036082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3206872926247622054772284 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3206872926247622054772284 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-236629871988493013693071 : Int) * 3206872926247622054772284 = (-236629871988493013693071 : Int) * 3206872926247622054772284 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G036082P06AtanReduced - ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G036082P06AtanReduced * ((q11EdgeS005G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G036082P06AtanDown_exact : rdn q11EdgeS005G036082P06AtanRatio = q11EdgeS005G036082P06AtanDown := by
  have hBridge1 : q11EdgeS005G036082P06AtanRatio = N3.frac (-236629871988493013693071) (3206872926247622054772284) := by simp only [q11EdgeS005G036082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3206872926247622054772284 : Nat) := by decide +kernel
  have hInt3 : (-81131152283 : Int) * 3206872926247622054772284 ≤ (-236629871988493013693071 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-236629871988493013693071 : Int) * 1099511627776 < ((-81131152283 : Int)+1) * 3206872926247622054772284 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G036082P06AtanRatio) = N3.frac (-81131152283) 1099511627776 := root129_rdn_cert (-81131152283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81131152283 : Int) * 1099511627776 = (-81131152283 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G036082P06AtanRatio) = q11EdgeS005G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G036082P06AtanUp_exact : rup q11EdgeS005G036082P06AtanRatio = q11EdgeS005G036082P06AtanUp := by
  have hBridge1 : q11EdgeS005G036082P06AtanRatio = N3.frac (-236629871988493013693071) (3206872926247622054772284) := by simp only [q11EdgeS005G036082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3206872926247622054772284 : Nat) := by decide +kernel
  have hInt3 : ((-81131152282 : Int)-1) * 3206872926247622054772284 < (-236629871988493013693071 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-236629871988493013693071 : Int) * 1099511627776 ≤ (-81131152282 : Int) * 3206872926247622054772284 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G036082P06AtanRatio) = N3.frac (-81131152282) 1099511627776 := root129_rup_cert (-81131152282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G036082P06AtanUp = N3.frac (-40565576141) (549755813888) := by simp only [q11EdgeS005G036082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-81131152282 : Int) * 549755813888 = (-40565576141 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G036082P06AtanRatio) = q11EdgeS005G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G036082P06AtanH0 : Rat := ((8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G036082P06AtanH1 : Rat := ((2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G036082P06AtanH2 : Rat := ((1219683196884424351247840514488562490161652161047552125222630007446951648813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G036082P06AtanH3 : Rat := ((144078666552855935088681698232454891482296958973519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G036082P06AtanH4 : Rat := ((13238943640924014896759135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G036082P06AtanP1 : Rat := ((6582263870767336112089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G036082P06AtanP2 : Rat := ((43326197664408994434088194557775862371943921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G036082P06AtanP3 : Rat := ((285184465544163465033936929590193962430636111780010867973278160969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G036082P06AtanP4 : Rat := ((1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G036082P06AtanP5 : Rat := ((12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G036082P06AtanP6 : Rat := ((81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G036082P06AtanH6_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 6 0 = q11EdgeS005G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G036082P06AtanH5_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 5 1 = q11EdgeS005G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G036082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6582263870767336112089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH6)) = q11EdgeS005G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 5 0 q11EdgeS005G036082P06AtanH6 q11EdgeS005G036082P06AtanH5 q11EdgeS005G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9d31f9f7a303271 : q11EdgeS005G036082P06AtanH4 = N3.frac (13238943640924014896759135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanH4_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 4 2 = q11EdgeS005G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH4 = N3.frac (13238943640924014896759135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9d31f9f7a303271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G036082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6582263870767336112089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6582263870767336112089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH5) = N3.frac (-6582263870767336112089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6582263870767336112089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13238943640924014896759135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH5)) = N3.frac (13238943640924014896759135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13238943640924014896759135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13238943640924014896759135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH5)) = q11EdgeS005G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 4 1 q11EdgeS005G036082P06AtanH5 q11EdgeS005G036082P06AtanH4 q11EdgeS005G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_031fed6a69c978fe : q11EdgeS005G036082P06AtanH3 = N3.frac (144078666552855935088681698232454891482296958973519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanH3_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 3 3 = q11EdgeS005G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH3 = N3.frac (144078666552855935088681698232454891482296958973519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_031fed6a69c978fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH4 = N3.frac (13238943640924014896759135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9d31f9f7a303271
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6582263870767336112089 : Int) * (13238943640924014896759135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-87142220414779116211871458065303923377194683015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH4) = N3.frac (-87142220414779116211871458065303923377194683015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-87142220414779116211871458065303923377194683015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144078666552855935088681698232454891482296958973519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH4)) = N3.frac (144078666552855935088681698232454891482296958973519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144078666552855935088681698232454891482296958973519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144078666552855935088681698232454891482296958973519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH4)) = q11EdgeS005G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 3 2 q11EdgeS005G036082P06AtanH4 q11EdgeS005G036082P06AtanH3 q11EdgeS005G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a193e2a1fd96cf94 : q11EdgeS005G036082P06AtanH2 = N3.frac (1219683196884424351247840514488562490161652161047552125222630007446951648813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanH2_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 2 4 = q11EdgeS005G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH2 = N3.frac (1219683196884424351247840514488562490161652161047552125222630007446951648813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a193e2a1fd96cf94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH3 = N3.frac (144078666552855935088681698232454891482296958973519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_031fed6a69c978fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6582263870767336112089 : Int) * (144078666552855935088681698232454891482296958973519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-948363801399197830676930705256008261358835897450362551128618009766771191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH3) = N3.frac (-948363801399197830676930705256008261358835897450362551128618009766771191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-948363801399197830676930705256008261358835897450362551128618009766771191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219683196884424351247840514488562490161652161047552125222630007446951648813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH3)) = N3.frac (1219683196884424351247840514488562490161652161047552125222630007446951648813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219683196884424351247840514488562490161652161047552125222630007446951648813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219683196884424351247840514488562490161652161047552125222630007446951648813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH3)) = q11EdgeS005G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 2 3 q11EdgeS005G036082P06AtanH3 q11EdgeS005G036082P06AtanH2 q11EdgeS005G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d46de35b6921a06e : q11EdgeS005G036082P06AtanH1 = N3.frac (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanH1_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 1 5 = q11EdgeS005G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH1 = N3.frac (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d46de35b6921a06e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH2 = N3.frac (1219683196884424351247840514488562490161652161047552125222630007446951648813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a193e2a1fd96cf94
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6582263870767336112089 : Int) * (1219683196884424351247840514488562490161652161047552125222630007446951648813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8028276640634349935244426533607630463273064494629886188173646741614802963092427281424935531800357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH2) = N3.frac (-8028276640634349935244426533607630463273064494629886188173646741614802963092427281424935531800357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8028276640634349935244426533607630463273064494629886188173646741614802963092427281424935531800357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH2)) = N3.frac (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH2)) = q11EdgeS005G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 1 4 q11EdgeS005G036082P06AtanH2 q11EdgeS005G036082P06AtanH1 q11EdgeS005G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9fdaa8a5f6e25a02 : q11EdgeS005G036082P06AtanH0 = N3.frac (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanH0_exact : hsum (-q11EdgeS005G036082P06AtanDown ^ 2) 0 6 = q11EdgeS005G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge8 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (-6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G036082P06AtanH0 = N3.frac (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fdaa8a5f6e25a02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G036082P06AtanH1 = N3.frac (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d46de35b6921a06e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6582263870767336112089 : Int) * (2459036749848016795231005644092225061902850658827304063100659410293048980313547407995096274879944923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16186028755413736641514584824174065480434990592358360880822206297404535133404644047873714715540390664196455782453274474147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH1) = N3.frac (-16186028755413736641514584824174065480434990592358360880822206297404535133404644047873714715540390664196455782453274474147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16186028755413736641514584824174065480434990592358360880822206297404535133404644047873714715540390664196455782453274474147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH1)) = N3.frac (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G036082P06AtanDown ^ 2)) * q11EdgeS005G036082P06AtanH1)) = q11EdgeS005G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G036082P06AtanDown ^ 2) 0 5 q11EdgeS005G036082P06AtanH1 q11EdgeS005G036082P06AtanH0 q11EdgeS005G036082P06AtanH1_exact hBridge33
theorem q11EdgeS005G036082P06AtanP0_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_90dd692614a026fc : q11EdgeS005G036082P06AtanP1 = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP1_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP1 = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90dd692614a026fc
  have hBridge2 : q11EdgeS005G036082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G036082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP0 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6582263870767336112089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6582263870767336112089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP0 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 0 q11EdgeS005G036082P06AtanP0 q11EdgeS005G036082P06AtanP1 q11EdgeS005G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d68b1bd81d4d1a4a : q11EdgeS005G036082P06AtanP2 = N3.frac (43326197664408994434088194557775862371943921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP2_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP2 = N3.frac (43326197664408994434088194557775862371943921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d68b1bd81d4d1a4a
  have hBridge2 : q11EdgeS005G036082P06AtanP1 = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90dd692614a026fc
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6582263870767336112089 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43326197664408994434088194557775862371943921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP1 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (43326197664408994434088194557775862371943921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43326197664408994434088194557775862371943921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43326197664408994434088194557775862371943921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP1 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 1 q11EdgeS005G036082P06AtanP1 q11EdgeS005G036082P06AtanP2 q11EdgeS005G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c3e4eef171a9d6e : q11EdgeS005G036082P06AtanP3 = N3.frac (285184465544163465033936929590193962430636111780010867973278160969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP3_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP3 = N3.frac (285184465544163465033936929590193962430636111780010867973278160969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c3e4eef171a9d6e
  have hBridge2 : q11EdgeS005G036082P06AtanP2 = N3.frac (43326197664408994434088194557775862371943921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d68b1bd81d4d1a4a
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43326197664408994434088194557775862371943921 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (285184465544163465033936929590193962430636111780010867973278160969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP2 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (285184465544163465033936929590193962430636111780010867973278160969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285184465544163465033936929590193962430636111780010867973278160969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (285184465544163465033936929590193962430636111780010867973278160969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP2 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 2 q11EdgeS005G036082P06AtanP2 q11EdgeS005G036082P06AtanP3 q11EdgeS005G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c325255b4204643 : q11EdgeS005G036082P06AtanP4 = N3.frac (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP4_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP4 = N3.frac (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c325255b4204643
  have hBridge2 : q11EdgeS005G036082P06AtanP3 = N3.frac (285184465544163465033936929590193962430636111780010867973278160969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c3e4eef171a9d6e
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285184465544163465033936929590193962430636111780010867973278160969 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP3 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP3 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 3 q11EdgeS005G036082P06AtanP3 q11EdgeS005G036082P06AtanP4 q11EdgeS005G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e8ee9beb8e44717 : q11EdgeS005G036082P06AtanP5 = N3.frac (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP5_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP5 = N3.frac (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e8ee9beb8e44717
  have hBridge2 : q11EdgeS005G036082P06AtanP4 = N3.frac (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c325255b4204643
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1877159404055439404285729150485287285192291034877772570824246517103074441212084368854241 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP4 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP4 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 4 q11EdgeS005G036082P06AtanP4 q11EdgeS005G036082P06AtanP5 q11EdgeS005G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94ba6b36e2f463c0 : q11EdgeS005G036082P06AtanP6 = N3.frac (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanP6_exact : (q11EdgeS005G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G036082P06AtanP6 = N3.frac (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94ba6b36e2f463c0
  have hBridge2 : q11EdgeS005G036082P06AtanP5 = N3.frac (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e8ee9beb8e44717
  have hBridge3 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81131152283 : Int) * (-81131152283 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6582263870767336112089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G036082P06AtanDown ^ 2) = (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanDown) := pow_two q11EdgeS005G036082P06AtanDown
  have hBridge10 : (q11EdgeS005G036082P06AtanDown ^ 2) = N3.frac (6582263870767336112089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12355958524985262466683483235742241114291476434416550602471134271321547676877514533489450842853132692479019449 : Int) * (6582263870767336112089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G036082P06AtanP5 * (q11EdgeS005G036082P06AtanDown ^ 2)) = N3.frac (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G036082P06AtanP5 * (q11EdgeS005G036082P06AtanDown ^ 2)) = q11EdgeS005G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G036082P06AtanDown ^ 2) 5 q11EdgeS005G036082P06AtanP5 q11EdgeS005G036082P06AtanP6 q11EdgeS005G036082P06AtanP5_exact hBridge19
def q11EdgeS005G036082P06AtanSeries : QI := ⟨((-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067 : Rat) / (45045 * 2 ^ 520)), ((-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G036082P06AtanShifted : QI := ⟨((2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082P06AtanPositive : QI := ⟨((20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G036082P06AtanValue : QI := ⟨((-1538736323463 : Rat) / 1099511627776), ((-1538736323461 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_92a3767f409a31f8 : q11EdgeS005G036082P06AtanSeries.lo = N3.frac (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b7956ebb7e48843 : q11EdgeS005G036082P06AtanSeries.hi = N3.frac (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanSeries_exact : atser q11EdgeS005G036082P06AtanRatio = q11EdgeS005G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G036082P06AtanRatio q11EdgeS005G036082P06AtanDown q11EdgeS005G036082P06AtanUp q11EdgeS005G036082P06AtanH0 q11EdgeS005G036082P06AtanP6 q11EdgeS005G036082P06AtanSeries
    q11EdgeS005G036082P06AtanDown_exact q11EdgeS005G036082P06AtanUp_exact q11EdgeS005G036082P06AtanH0_exact q11EdgeS005G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06AtanDown = N3.frac (-81131152283) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G036082P06AtanUp = N3.frac (-40565576141) (549755813888) := by simp only [q11EdgeS005G036082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G036082P06AtanH0 = N3.frac (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9fdaa8a5f6e25a02
  have hBridge7 : q11EdgeS005G036082P06AtanP6 = N3.frac (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_94ba6b36e2f463c0
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-81131152283 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G036082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-81131152283 : Int) * (8931309798815724526516245346166262079071995581560901111077412464115939475154950095343847434400137195261208035103116790073693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-724607455374368639615767572653205058974078260848320614881525448827792558526407351206607055447436383544829575058494177903402929575191119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) = N3.frac (-724607455374368639615767572653205058974078260848320614881525448827792558526407351206607055447436383544829575058494177903402929575191119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G036082P06AtanDown) = N3.frac (81131152283) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-81131152283) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (81131152283 : Int) * (81330179387710158592612896895584968239695786722004514181769240162453131193599058775532959354646610834271077404460878865198675018961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) = N3.frac (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat)) = N3.frac (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-724607455374368639615767572653205058974078260848320614881525448827792558526407351206607055447436383544829575058494177903402929575191119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) - (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat))) = N3.frac (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-724607455374368639615767572653205058974078260848320614881525448827792558526407351206607055447436383544829575058494177903402929575191119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6598411169108020575443357896905482008620477318136437627094553365985184645718062792363232039887483587245084456203795946728449932013152803437963 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11387956604535259876500574473678048801468911457030325053443406166439045120593498393685106920750697661169078208732136986430848444841080905561018189689882392920477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) + (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat))) = N3.frac (-11387956604535259876500574473678048801468911457030325053443406166439045120593498393685106920750697661169078208732136986430848444841080905561018189689882392920477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-40565576141 : Int) * 1099511627776 - (-81131152283 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G036082P06AtanUp - q11EdgeS005G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11387956604535259876500574473678048801468911457030325053443406166439045120593498393685106920750697661169078208732136986430848444841080905561018189689882392920477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) + (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P06AtanUp - q11EdgeS005G036082P06AtanDown)) = N3.frac (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G036082P06AtanSeries.lo = N3.frac (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92a3767f409a31f8
  have hBridge53 : q11EdgeS005G036082P06AtanSeries.hi = N3.frac (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7956ebb7e48843
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) - (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat))) = q11EdgeS005G036082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G036082P06AtanDown * q11EdgeS005G036082P06AtanH0) + (((-q11EdgeS005G036082P06AtanDown) * q11EdgeS005G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G036082P06AtanUp - q11EdgeS005G036082P06AtanDown)) = q11EdgeS005G036082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ee8a2418d6f4e2f7 : q11EdgeS005G036082P06AtanShifted.lo = N3.frac (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2863027178e8cb0 : q11EdgeS005G036082P06AtanShifted.hi = N3.frac (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanShifted_exact : atanS q11EdgeS005G036082P06AtanReduced = q11EdgeS005G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G036082P06AtanReduced q11EdgeS005G036082P06AtanRatio q11EdgeS005G036082P06AtanIndex q11EdgeS005G036082P06AtanSeries q11EdgeS005G036082P06AtanShifted
    q11EdgeS005G036082P06AtanIndex_exact q11EdgeS005G036082P06AtanRatio_exact q11EdgeS005G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G036082P06AtanSeries.lo = N3.frac (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92a3767f409a31f8
  have hBridge9 : q11EdgeS005G036082P06AtanSeries.hi = N3.frac (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b7956ebb7e48843
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11387956604535305603489976392260636623939137012020644793351220851951800885848324671014701746925848738367114628993396594866129937146991733719047040838810218004067 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G036082P06AtanSeries.lo) = N3.frac (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11387956604394640713051590603615464754252878280787879450107062540948594395347173523709970578392378472756583212891242582318484683512755451496544648878260551942557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G036082P06AtanSeries.hi) = N3.frac (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G036082P06AtanShifted.lo = N3.frac (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8a2418d6f4e2f7
  have hBridge21 : q11EdgeS005G036082P06AtanShifted.hi = N3.frac (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2863027178e8cb0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G036082P06AtanSeries.lo) = q11EdgeS005G036082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G036082P06AtanSeries.hi) = q11EdgeS005G036082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G036082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_312a86fd19861b6f : q11EdgeS005G036082P06AtanPositive.lo = N3.frac (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8975a1a0bdd6212 : q11EdgeS005G036082P06AtanPositive.hi = N3.frac (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G036082P06AtanPositive_exact : atanP q11EdgeS005G036082P06AtanMagnitude = q11EdgeS005G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G036082P06AtanMagnitude q11EdgeS005G036082P06AtanReduced q11EdgeS005G036082P06AtanShifted q11EdgeS005G036082P06AtanPositive
    q11EdgeS005G036082P06AtanReduced_exact q11EdgeS005G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06AtanMagnitude = N3.frac (768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 132961966958450000000000 < (768477739822293013693071 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G036082P06AtanShifted.lo = N3.frac (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee8a2418d6f4e2f7
  have hBridge24 : q11EdgeS005G036082P06AtanShifted.hi = N3.frac (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2863027178e8cb0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2526167273416490080545160252368987032683998622222159477454007581215376600693781985409477595671050399950886312016547341828320604201927924737345581452053515599981321221209879283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P06AtanShifted.hi) = N3.frac (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2526167273403075231192551514495360782960791296026691843184668971129110876257277168035844786868482185298024515149582121093095158837846967565639901376408364244042658014692347149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P06AtanShifted.lo) = N3.frac (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G036082P06AtanPositive.lo = N3.frac (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_312a86fd19861b6f
  have hBridge46 : q11EdgeS005G036082P06AtanPositive.hi = N3.frac (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8975a1a0bdd6212
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G036082P06AtanShifted.hi) = q11EdgeS005G036082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G036082P06AtanShifted.lo) = q11EdgeS005G036082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G036082P06AtanValue_exact : atanI q11EdgeS005G036082P06AtanArgument = q11EdgeS005G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G036082P06AtanArgument q11EdgeS005G036082P06AtanMagnitude q11EdgeS005G036082P06AtanPositive q11EdgeS005G036082P06AtanValue
    q11EdgeS005G036082P06AtanMagnitude_exact q11EdgeS005G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06AtanArgument = N3.frac (-768477739822293013693071) (132961966958450000000000) := by simp only [q11EdgeS005G036082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (132961966958450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-768477739822293013693071 : Int) * 1 < (0 : Int) * 132961966958450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G036082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G036082P06AtanPositive.lo = N3.frac (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_312a86fd19861b6f
  have hBridge10 : q11EdgeS005G036082P06AtanPositive.hi = N3.frac (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8975a1a0bdd6212
  have hBridge11 : (-q11EdgeS005G036082P06AtanPositive.hi) = N3.frac (-20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1538736323463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7256232984636812525958656595144791189900706779469918873124455976754959660732634738055741546887316707417591023326885897362212375868269181727733515733257893986682871556555669504 rfl
  have hInt14 : (-20635205705057421698854142053336378529236013582852034316608912676025511204648561914410706334260929448851010761502681149696564901965148099540768966262761283664485853480085385971 : Int) * 1099511627776 < ((-1538736323463 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7488755008631358527515756394215129191259157316931066471103029990834075025172221794415948583994718568468578045325708442498806756242671571280984836793086298013317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G036082P06AtanPositive.hi)) = N3.frac (-1538736323463) 1099511627776 := root129_rdn_cert (-1538736323463 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G036082P06AtanPositive.lo) = N3.frac (-20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1538736323461 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7261027920486723394035254844271110308934087525187471789336302360832610988696482523153678965660005563712514190568443459891178914193548396864602635733482275127042802835100008447 rfl
  have hInt19 : (-20635205705044006849427808375496411424245434191709767080433774745457240553490919667199128352028836951535790513981305752581908611257804170669758190526561428543503598510936132877 : Int) * 1099511627776 ≤ (-1538736323461 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7483960072781447659439158145088810072225776571213513554891183606756423697208374009318011165222029712173654878084150879969840217917392356144115716792861916872957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G036082P06AtanPositive.lo)) = N3.frac (-1538736323461) 1099511627776 := root129_rup_cert (-1538736323461 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G036082P06AtanValue.lo = N3.frac (-1538736323463) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G036082P06AtanValue.hi = N3.frac (-1538736323461) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1538736323463 : Int) * 1099511627776 = (-1538736323463 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G036082P06AtanPositive.hi)) = q11EdgeS005G036082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1538736323461 : Int) * 1099511627776 = (-1538736323461 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G036082P06AtanPositive.lo)) = q11EdgeS005G036082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G036082P06 : EV := ⟨⟨((385428275327 : Rat) / 549755813888), ((48178534417 : Rat) / 68719476736)⟩, ⟨((303875924021 : Rat) / 2199023255552), ((303875924051 : Rat) / 2199023255552)⟩, ⟨((-1538736323463 : Rat) / 1099511627776), ((-1538736323461 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G036082P06AtU_exact : edge q11EdgeS005G036082P06U q11EdgeS005G036082Y = q11EdgeS005G036082P06 := by
  refine q11Edge082_exact q11EdgeS005G036082P06U q11EdgeS005G036082Y q11EdgeS005G036082P06LogArgument q11EdgeS005G036082P06AtanArgument q11EdgeS005G036082P06LogValue q11EdgeS005G036082P06AtanValue q11EdgeS005G036082P06
    q11EdgeS005G036082P06LogArgument_exact q11EdgeS005G036082P06AtanArgument_exact q11EdgeS005G036082P06LogValue_exact q11EdgeS005G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G036082P06U = N3.frac (-768477739822293013693071) (679239036534770486605000) := by simp only [q11EdgeS005G036082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-768477739822293013693071 : Int) * 1 < (0 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge19 : q11EdgeS005G036082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (135847807306954097321 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 135847807306954097321 ≤ (26592393391690000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G036082P06LogValue.lo = N3.frac (303875924021) (1099511627776) := by simp only [q11EdgeS005G036082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G036082P06LogValue.hi = N3.frac (303875924051) (1099511627776) := by simp only [q11EdgeS005G036082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (303875924021 : Int) * (2199023255552 : Int) = (303875924021 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) = N3.frac (303875924021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (303875924051 : Int) * (2199023255552 : Int) = (303875924051 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) = N3.frac (303875924051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G036082P06AtanValue.lo = N3.frac (-1538736323463) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G036082P06AtanValue.hi = N3.frac (-1538736323461) (1099511627776) := by simp only [q11EdgeS005G036082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((303875924051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1895147331501 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1895147331501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-768477739822293013693071 : Int) * (-1895147331501 : Int) * (1493662437418694864299254307880960000 : Int) = (1456378537942138366851338758703729571 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (1456378537942138366851338758703729571) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (26592393391690000000 : Int) * (-1538736323463 : Int) * (1166923779233355362733792428032 : Int) = (-319677200309459746064238046875 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.lo) = N3.frac (-319677200309459746064238046875) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1456378537942138366851338758703729571 : Int) * 1166923779233355362733792428032 + (-319677200309459746064238046875 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (1047191721546029891889114058703729571 : Int) * 1493662437418694864299254307880960000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.lo)) = N3.frac (1047191721546029891889114058703729571) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((303875924021 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1895147331531 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1895147331531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-768477739822293013693071 : Int) * (-1895147331531 : Int) * (1493662437418694864299254307880960000 : Int) = (1456378537965192699046007549114521701 : Int) * 679239036534770486605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (1456378537965192699046007549114521701) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (26592393391690000000 : Int) * (-1538736323461 : Int) * (1166923779233355362733792428032 : Int) = (-319677200309044239917492890625 : Int) * 135847807306954097321 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.hi) = N3.frac (-319677200309044239917492890625) (1166923779233355362733792428032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166923779233355362733792428032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1493662437418694864299254307880960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1456378537965192699046007549114521701 : Int) * 1166923779233355362733792428032 + (-319677200309044239917492890625 : Int) * 1493662437418694864299254307880960000) * (1493662437418694864299254307880960000 : Int) = (1047191721569616071951616649114521701 : Int) * 1493662437418694864299254307880960000 * 1166923779233355362733792428032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.hi)) = N3.frac (1047191721569616071951616649114521701) (1493662437418694864299254307880960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt79 : (770856550654 : Int) * 1493662437418694864299254307880960000 ≤ (1047191721546029891889114058703729571 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1047191721546029891889114058703729571 : Int) * 1099511627776 < ((770856550654 : Int)+1) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.lo))) = N3.frac (770856550654) 1099511627776 := root129_rdn_cert (770856550654 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1493662437418694864299254307880960000 : Nat) := by decide +kernel
  have hInt83 : ((770856550672 : Int)-1) * 1493662437418694864299254307880960000 < (1047191721569616071951616649114521701 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1047191721569616071951616649114521701 : Int) * 1099511627776 ≤ (770856550672 : Int) * 1493662437418694864299254307880960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.hi))) = N3.frac (770856550672) 1099511627776 := root129_rup_cert (770856550672 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G036082P06.g.lo = N3.frac (385428275327) (549755813888) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (770856550654 : Int) * 549755813888 = (385428275327 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.lo))) = q11EdgeS005G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G036082P06.g.hi = N3.frac (48178534417) (68719476736) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (770856550672 : Int) * 68719476736 = (48178534417 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G036082Y * q11EdgeS005G036082P06AtanValue.hi))) = q11EdgeS005G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G036082P06.l.lo = N3.frac (303875924021) (2199023255552) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (303875924021 : Int) * 2199023255552 = (303875924021 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.lo) = q11EdgeS005G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G036082P06.l.hi = N3.frac (303875924051) (2199023255552) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (303875924051 : Int) * 2199023255552 = (303875924051 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G036082P06LogValue.hi) = q11EdgeS005G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G036082P06.a.lo = N3.frac (-1538736323463) (1099511627776) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1538736323463 : Int) * 1099511627776 = (-1538736323463 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G036082P06AtanValue.lo = q11EdgeS005G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G036082P06.a.hi = N3.frac (-1538736323461) (1099511627776) := by simp only [q11EdgeS005G036082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1538736323461 : Int) * 1099511627776 = (-1538736323461 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G036082P06AtanValue.hi = q11EdgeS005G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G036082P06_exact : edge (q11EdgeS005G036082X - pinnedEdge 6) q11EdgeS005G036082Y = q11EdgeS005G036082P06 := by
  rw [q11EdgeS005G036082P06U_exact]
  exact q11EdgeS005G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
