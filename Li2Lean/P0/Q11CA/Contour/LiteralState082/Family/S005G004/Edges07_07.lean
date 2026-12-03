/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082P07U : Rat := ((14787561121415648723 : Rat) / 66718653057233650625)
def q11EdgeS005G004082P07LogArgument : Rat := ((5883970098585189077596226617076931530729 : Rat) / 4451378665771513155220907013864562890625)
def q11EdgeS005G004082P07AtanArgument : Rat := ((14787561121415648723 : Rat) / 75268174779687500000)
theorem q11EdgeS005G004082P07U_exact : q11EdgeS005G004082X - pinnedEdge 7 = q11EdgeS005G004082P07U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (36 : Int) * 533749224457869205000) * (66718653057233650625 : Int) = (14787561121415648723 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 7) = N3.frac (14787561121415648723) (66718653057233650625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P07U = N3.frac (14787561121415648723) (66718653057233650625) := by simp only [q11EdgeS005G004082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14787561121415648723 : Int) * 66718653057233650625 = (14787561121415648723 : Int) * 66718653057233650625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 7) = q11EdgeS005G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P07LogArgument_exact : q11EdgeS005G004082P07U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P07LogArgument := by
  have hBridge1 : q11EdgeS005G004082P07U = N3.frac (14787561121415648723) (66718653057233650625) := by simp only [q11EdgeS005G004082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14787561121415648723 : Int) * (14787561121415648723 : Int) * (4451378665771513155220907013864562890625 : Int) = (218671963919603638433628960826931530729 : Int) * 66718653057233650625 * 66718653057233650625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07U * q11EdgeS005G004082P07U) = N3.frac (218671963919603638433628960826931530729) (4451378665771513155220907013864562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07U ^ 2) = (q11EdgeS005G004082P07U * q11EdgeS005G004082P07U) := pow_two q11EdgeS005G004082P07U
  have hBridge8 : (q11EdgeS005G004082P07U ^ 2) = N3.frac (218671963919603638433628960826931530729) (4451378665771513155220907013864562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((218671963919603638433628960826931530729 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 4451378665771513155220907013864562890625) * (4451378665771513155220907013864562890625 : Int) = (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P07U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P07LogArgument = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := by simp only [q11EdgeS005G004082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 = (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P07U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P07AtanArgument_exact : q11EdgeS005G004082P07U / q11EdgeS005G004082Y = q11EdgeS005G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P07U = N3.frac (14787561121415648723) (66718653057233650625) := by simp only [q11EdgeS005G004082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (14787561121415648723 : Int) * 106749844891573841 * (75268174779687500000 : Int) = (14787561121415648723 : Int) * 66718653057233650625 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07U / q11EdgeS005G004082Y) = N3.frac (14787561121415648723) (75268174779687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P07AtanArgument = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14787561121415648723 : Int) * 75268174779687500000 = (14787561121415648723 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P07U / q11EdgeS005G004082Y) = q11EdgeS005G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P07LogK : Int := 0
def q11EdgeS005G004082P07LogDown : Rat := ((726684250727 : Rat) / 549755813888)
def q11EdgeS005G004082P07LogUp : Rat := ((1453368501455 : Rat) / 1099511627776)
def q11EdgeS005G004082P07LogY : Rat := ((176928436839 : Rat) / 1276440064615)
theorem q11EdgeS005G004082P07LogK_exact : logRed q11EdgeS005G004082P07LogArgument = q11EdgeS005G004082P07LogK := by
  have hBridge1 : q11EdgeS005G004082P07LogArgument = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := by simp only [q11EdgeS005G004082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4451378665771513155220907013864562890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1247363695517304624433947668905611378119 : Int) * 5883970098585189077596226617076931530729 + (-1648803940882541551059508606324242424350 : Int) * 4451378665771513155220907013864562890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P07LogArgument.num = (5883970098585189077596226617076931530729 : Int) ∧ q11EdgeS005G004082P07LogArgument.den = (4451378665771513155220907013864562890625 : Nat) := N3.canonical hInt2 (1247363695517304624433947668905611378119) (-1648803940882541551059508606324242424350) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5883970098585189077596226617076931530729 := by decide +kernel
  have hInt6 : (5883970098585189077596226617076931530729 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5883970098585189077596226617076931530729 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 4451378665771513155220907013864562890625 := by decide +kernel
  have hInt9 : (4451378665771513155220907013864562890625 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 4451378665771513155220907013864562890625 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8902757331543026310441814027729125781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5883970098585189077596226617076931530729 : Int) * 1 * (8902757331543026310441814027729125781250 : Int) = (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P07LogArgument / pow2z (1 : Int)) = N3.frac (5883970098585189077596226617076931530729) (8902757331543026310441814027729125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8902757331543026310441814027729125781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5883970098585189077596226617076931530729 : Int) * 3 ≤ (4 : Int) * 8902757331543026310441814027729125781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (8902757331543026310441814027729125781250 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (5883970098585189077596226617076931530729 : Int) * 3 < (2 : Int) * 8902757331543026310441814027729125781250 := by decide +kernel
  have hBridge46 : (q11EdgeS005G004082P07LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 131 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5883970098585189077596226617076931530729 : Int) - (Nat.log2 4451378665771513155220907013864562890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G004082P07LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G004082P07LogDown_exact : rdn (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK) = q11EdgeS005G004082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogArgument = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := by simp only [q11EdgeS005G004082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5883970098585189077596226617076931530729 : Int) * 1 * (4451378665771513155220907013864562890625 : Int) = (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK) = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4451378665771513155220907013864562890625 : Nat) := by decide +kernel
  have hInt17 : (1453368501454 : Int) * 4451378665771513155220907013864562890625 ≤ (5883970098585189077596226617076931530729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5883970098585189077596226617076931530729 : Int) * 1099511627776 < ((1453368501454 : Int)+1) * 4451378665771513155220907013864562890625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK)) = N3.frac (1453368501454) 1099511627776 := root129_rdn_cert (1453368501454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P07LogDown = N3.frac (726684250727) (549755813888) := by simp only [q11EdgeS005G004082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453368501454 : Int) * 549755813888 = (726684250727 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK)) = q11EdgeS005G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P07LogUp_exact : rup (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK) = q11EdgeS005G004082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogArgument = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := by simp only [q11EdgeS005G004082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4451378665771513155220907013864562890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5883970098585189077596226617076931530729 : Int) * 1 * (4451378665771513155220907013864562890625 : Int) = (5883970098585189077596226617076931530729 : Int) * 4451378665771513155220907013864562890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK) = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4451378665771513155220907013864562890625 : Nat) := by decide +kernel
  have hInt17 : ((1453368501455 : Int)-1) * 4451378665771513155220907013864562890625 < (5883970098585189077596226617076931530729 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5883970098585189077596226617076931530729 : Int) * 1099511627776 ≤ (1453368501455 : Int) * 4451378665771513155220907013864562890625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK)) = N3.frac (1453368501455) 1099511627776 := root129_rup_cert (1453368501455 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P07LogUp = N3.frac (1453368501455) (1099511627776) := by simp only [q11EdgeS005G004082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1453368501455 : Int) * 1099511627776 = (1453368501455 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P07LogArgument / pow2z q11EdgeS005G004082P07LogK)) = q11EdgeS005G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P07LogY_exact : logCoordinate q11EdgeS005G004082P07LogDown = q11EdgeS005G004082P07LogY := by
  have hBridge1 : q11EdgeS005G004082P07LogDown = N3.frac (726684250727) (549755813888) := by simp only [q11EdgeS005G004082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((726684250727 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (176928436839 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P07LogDown - (1 : Rat)) = N3.frac (176928436839) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((726684250727 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1276440064615 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P07LogDown + (1 : Rat)) = N3.frac (1276440064615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (176928436839 : Int) * 549755813888 * (1276440064615 : Int) = (176928436839 : Int) * 549755813888 * (1276440064615 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P07LogDown - (1 : Rat)) / (q11EdgeS005G004082P07LogDown + (1 : Rat))) = N3.frac (176928436839) (1276440064615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P07LogDown = ((q11EdgeS005G004082P07LogDown - (1 : Rat)) / (q11EdgeS005G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P07LogDown = N3.frac (176928436839) (1276440064615) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (176928436839 : Int) * 1276440064615 = (176928436839 : Int) * 1276440064615 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P07LogDown = q11EdgeS005G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P07LogH0 : Rat := ((11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716 : Rat) / 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625)
def q11EdgeS005G004082P07LogH1 : Rat := ((7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313 : Rat) / 21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875)
def q11EdgeS005G004082P07LogH2 : Rat := ((877084273377947153824986640317782203247051336064077472597068960058298976 : Rat) / 4325163841716692309206188306186765343855399284965362739201639017720140625)
def q11EdgeS005G004082P07LogH3 : Rat := ((2694908631896671795488872187108575064224247177317 : Rat) / 18582312061276387471460161911385242417498787054375)
def q11EdgeS005G004082P07LogH4 : Rat := ((1654911333632584294262524 : Rat) / 14663693146989108375884025)
def q11EdgeS005G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P07LogP1 : Rat := ((31303671762292012311921 : Rat) / 1629299238554345375098225)
def q11EdgeS005G004082P07LogP2 : Rat := ((979919865801318299769760758539917447398710241 : Rat) / 2654616008753769638780023130197891773928398150625)
def q11EdgeS005G004082P07LogP3 : Rat := ((30675089832393705828386469978567086909052430064591296926947989082961 : Rat) / 4325163841716692309206188306186765343855399284965362739201639017720140625)
def q11EdgeS005G004082P07LogP4 : Rat := ((960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081 : Rat) / 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625)
def q11EdgeS005G004082P07LogP5 : Rat := ((30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601 : Rat) / 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625)
def q11EdgeS005G004082P07LogP6 : Rat := ((940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521 : Rat) / 18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625)
theorem q11EdgeS005G004082P07LogH6_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 6 0 = q11EdgeS005G004082P07LogH6 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P07LogH5_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 5 1 = q11EdgeS005G004082P07LogH5 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1629299238554345375098225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH6)) = q11EdgeS005G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 5 0 q11EdgeS005G004082P07LogH6 q11EdgeS005G004082P07LogH5 q11EdgeS005G004082P07LogH6_exact hBridge32
theorem q11EdgeS005G004082P07LogH4_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 4 2 = q11EdgeS005G004082P07LogH4 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH4 = N3.frac (1654911333632584294262524) (14663693146989108375884025) := by simp only [q11EdgeS005G004082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (1 : Int) * (1629299238554345375098225 : Int) = (2845788342026546573811 : Int) * 1629299238554345375098225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH5) = N3.frac (2845788342026546573811) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14663693146989108375884025 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1629299238554345375098225 + (2845788342026546573811 : Int) * 9) * (14663693146989108375884025 : Int) = (1654911333632584294262524 : Int) * 9 * 1629299238554345375098225 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH5)) = N3.frac (1654911333632584294262524) (14663693146989108375884025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14663693146989108375884025 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14663693146989108375884025 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1654911333632584294262524 : Int) * 14663693146989108375884025 = (1654911333632584294262524 : Int) * 14663693146989108375884025 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH5)) = q11EdgeS005G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 4 1 q11EdgeS005G004082P07LogH5 q11EdgeS005G004082P07LogH4 q11EdgeS005G004082P07LogH5_exact hBridge32
theorem q11EdgeS005G004082P07LogH3_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 3 3 = q11EdgeS005G004082P07LogH3 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH3 = N3.frac (2694908631896671795488872187108575064224247177317) (18582312061276387471460161911385242417498787054375) := by simp only [q11EdgeS005G004082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH4 = N3.frac (1654911333632584294262524) (14663693146989108375884025) := by simp only [q11EdgeS005G004082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14663693146989108375884025 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (1654911333632584294262524 : Int) * (2654616008753769638780023130197891773928398150625 : Int) = (5756089020414593815549865272954755756549860956 : Int) * 1629299238554345375098225 * 14663693146989108375884025 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH4) = N3.frac (5756089020414593815549865272954755756549860956) (2654616008753769638780023130197891773928398150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18582312061276387471460161911385242417498787054375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2654616008753769638780023130197891773928398150625 + (5756089020414593815549865272954755756549860956 : Int) * 7) * (18582312061276387471460161911385242417498787054375 : Int) = (2694908631896671795488872187108575064224247177317 : Int) * 7 * 2654616008753769638780023130197891773928398150625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH4)) = N3.frac (2694908631896671795488872187108575064224247177317) (18582312061276387471460161911385242417498787054375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18582312061276387471460161911385242417498787054375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18582312061276387471460161911385242417498787054375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2694908631896671795488872187108575064224247177317 : Int) * 18582312061276387471460161911385242417498787054375 = (2694908631896671795488872187108575064224247177317 : Int) * 18582312061276387471460161911385242417498787054375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH4)) = q11EdgeS005G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 3 2 q11EdgeS005G004082P07LogH4 q11EdgeS005G004082P07LogH3 q11EdgeS005G004082P07LogH4_exact hBridge32
theorem q11EdgeS005G004082P07LogH2_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 2 4 = q11EdgeS005G004082P07LogH2 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH2 = N3.frac (877084273377947153824986640317782203247051336064077472597068960058298976) (4325163841716692309206188306186765343855399284965362739201639017720140625) := by simp only [q11EdgeS005G004082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH3 = N3.frac (2694908631896671795488872187108575064224247177317) (18582312061276387471460161911385242417498787054375) := by simp only [q11EdgeS005G004082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18582312061276387471460161911385242417498787054375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (2694908631896671795488872187108575064224247177317 : Int) * (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) = (12051505034608691983748979080429134475971479071004924756741156514270851 : Int) * 1629299238554345375098225 * 18582312061276387471460161911385242417498787054375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH3) = N3.frac (12051505034608691983748979080429134475971479071004924756741156514270851) (4325163841716692309206188306186765343855399284965362739201639017720140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 + (12051505034608691983748979080429134475971479071004924756741156514270851 : Int) * 5) * (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) = (877084273377947153824986640317782203247051336064077472597068960058298976 : Int) * 5 * 4325163841716692309206188306186765343855399284965362739201639017720140625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH3)) = N3.frac (877084273377947153824986640317782203247051336064077472597068960058298976) (4325163841716692309206188306186765343855399284965362739201639017720140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (877084273377947153824986640317782203247051336064077472597068960058298976 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 = (877084273377947153824986640317782203247051336064077472597068960058298976 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH3)) = q11EdgeS005G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 2 3 q11EdgeS005G004082P07LogH3 q11EdgeS005G004082P07LogH2 q11EdgeS005G004082P07LogH3_exact hBridge32
theorem q11EdgeS005G004082P07LogH1_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 1 5 = q11EdgeS005G004082P07LogH1 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH1 = N3.frac (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313) (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875) := by simp only [q11EdgeS005G004082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH2 = N3.frac (877084273377947153824986640317782203247051336064077472597068960058298976) (4325163841716692309206188306186765343855399284965362739201639017720140625) := by simp only [q11EdgeS005G004082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (877084273377947153824986640317782203247051336064077472597068960058298976 : Int) * (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) = (27455958201691652079138149323148405629306999669810954775287439596314804159879606802924386892896 : Int) * 1629299238554345375098225 * 4325163841716692309206188306186765343855399284965362739201639017720140625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH2) = N3.frac (27455958201691652079138149323148405629306999669810954775287439596314804159879606802924386892896) (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 + (27455958201691652079138149323148405629306999669810954775287439596314804159879606802924386892896 : Int) * 3) * (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 : Int) = (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313 : Int) * 3 * 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH2)) = N3.frac (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313) (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313 : Int) * 21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 = (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313 : Int) * 21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH2)) = q11EdgeS005G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 1 4 q11EdgeS005G004082P07LogH2 q11EdgeS005G004082P07LogH1 q11EdgeS005G004082P07LogH2_exact hBridge32
theorem q11EdgeS005G004082P07LogH0_exact : hsum (q11EdgeS005G004082P07LogY ^ 2) 0 6 = q11EdgeS005G004082P07LogH0 := by
  have hBridge1 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge8 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P07LogH0 = N3.frac (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := by simp only [q11EdgeS005G004082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P07LogH1 = N3.frac (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313) (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875) := by simp only [q11EdgeS005G004082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31303671762292012311921 : Int) * (7129354028536868919705237100383195188301826137140963519999737963150920566995766562742693348569313 : Int) * (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) = (74391652795497461643349540695003280864970835588068712779580212362345171433768099581426704336946849281735193402281560091 : Int) * 1629299238554345375098225 * 21140958461795381890403467957241249914241715414394591967021626933085928463548383227001760563671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH1) = N3.frac (74391652795497461643349540695003280864970835588068712779580212362345171433768099581426704336946849281735193402281560091) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 + (74391652795497461643349540695003280864970835588068712779580212362345171433768099581426704336946849281735193402281560091 : Int) * 1) * (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) = (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716 : Int) * 1 * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH1)) = N3.frac (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 = (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P07LogY ^ 2) * q11EdgeS005G004082P07LogH1)) = q11EdgeS005G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 0 5 q11EdgeS005G004082P07LogH1 q11EdgeS005G004082P07LogH0 q11EdgeS005G004082P07LogH1_exact hBridge32
theorem q11EdgeS005G004082P07LogP0_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P07LogP0 := by
  have hBridge1 : q11EdgeS005G004082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P07LogP1_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P07LogP1 := by
  have hBridge1 : q11EdgeS005G004082P07LogP1 = N3.frac (31303671762292012311921) (1629299238554345375098225) := by simp only [q11EdgeS005G004082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (31303671762292012311921 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP0 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31303671762292012311921 : Int) * 1629299238554345375098225 = (31303671762292012311921 : Int) * 1629299238554345375098225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP0 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 0 q11EdgeS005G004082P07LogP0 q11EdgeS005G004082P07LogP1 q11EdgeS005G004082P07LogP0_exact hBridge19
theorem q11EdgeS005G004082P07LogP2_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P07LogP2 := by
  have hBridge1 : q11EdgeS005G004082P07LogP2 = N3.frac (979919865801318299769760758539917447398710241) (2654616008753769638780023130197891773928398150625) := by simp only [q11EdgeS005G004082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP1 = N3.frac (31303671762292012311921) (1629299238554345375098225) := by simp only [q11EdgeS005G004082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31303671762292012311921 : Int) * (31303671762292012311921 : Int) * (2654616008753769638780023130197891773928398150625 : Int) = (979919865801318299769760758539917447398710241 : Int) * 1629299238554345375098225 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP1 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (979919865801318299769760758539917447398710241) (2654616008753769638780023130197891773928398150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (979919865801318299769760758539917447398710241 : Int) * 2654616008753769638780023130197891773928398150625 = (979919865801318299769760758539917447398710241 : Int) * 2654616008753769638780023130197891773928398150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP1 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 1 q11EdgeS005G004082P07LogP1 q11EdgeS005G004082P07LogP2 q11EdgeS005G004082P07LogP1_exact hBridge19
theorem q11EdgeS005G004082P07LogP3_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P07LogP3 := by
  have hBridge1 : q11EdgeS005G004082P07LogP3 = N3.frac (30675089832393705828386469978567086909052430064591296926947989082961) (4325163841716692309206188306186765343855399284965362739201639017720140625) := by simp only [q11EdgeS005G004082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP2 = N3.frac (979919865801318299769760758539917447398710241) (2654616008753769638780023130197891773928398150625) := by simp only [q11EdgeS005G004082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (2654616008753769638780023130197891773928398150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (979919865801318299769760758539917447398710241 : Int) * (31303671762292012311921 : Int) * (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) = (30675089832393705828386469978567086909052430064591296926947989082961 : Int) * 2654616008753769638780023130197891773928398150625 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP2 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (30675089832393705828386469978567086909052430064591296926947989082961) (4325163841716692309206188306186765343855399284965362739201639017720140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30675089832393705828386469978567086909052430064591296926947989082961 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 = (30675089832393705828386469978567086909052430064591296926947989082961 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP2 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 2 q11EdgeS005G004082P07LogP2 q11EdgeS005G004082P07LogP3 q11EdgeS005G004082P07LogP2_exact hBridge19
theorem q11EdgeS005G004082P07LogP4_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P07LogP4 := by
  have hBridge1 : q11EdgeS005G004082P07LogP4 = N3.frac (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081) (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625) := by simp only [q11EdgeS005G004082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP3 = N3.frac (30675089832393705828386469978567086909052430064591296926947989082961) (4325163841716692309206188306186765343855399284965362739201639017720140625) := by simp only [q11EdgeS005G004082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (4325163841716692309206188306186765343855399284965362739201639017720140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30675089832393705828386469978567086909052430064591296926947989082961 : Int) * (31303671762292012311921 : Int) * (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) = (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081 : Int) * 4325163841716692309206188306186765343855399284965362739201639017720140625 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP3 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081) (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081 : Int) * 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 = (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081 : Int) * 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP3 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 3 q11EdgeS005G004082P07LogP3 q11EdgeS005G004082P07LogP4 q11EdgeS005G004082P07LogP3_exact hBridge19
theorem q11EdgeS005G004082P07LogP5_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P07LogP5 := by
  have hBridge1 : q11EdgeS005G004082P07LogP5 = N3.frac (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := by simp only [q11EdgeS005G004082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP4 = N3.frac (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081) (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625) := by simp only [q11EdgeS005G004082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (960242943392073665906938004727367169265021851557536951649623614674584395985919310278278081 : Int) * (31303671762292012311921 : Int) * (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) = (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601 : Int) * 7046986153931793963467822652413749971413905138131530655673875644361976154516127742333920187890625 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP4 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 = (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP4 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 4 q11EdgeS005G004082P07LogP4 q11EdgeS005G004082P07LogP5 q11EdgeS005G004082P07LogP4_exact hBridge19
theorem q11EdgeS005G004082P07LogP6_exact : (q11EdgeS005G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P07LogP6 := by
  have hBridge1 : q11EdgeS005G004082P07LogP6 = N3.frac (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521) (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625) := by simp only [q11EdgeS005G004082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P07LogP5 = N3.frac (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := by simp only [q11EdgeS005G004082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge10 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge9.trans hBridge8
  have hInt11 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30059129912002623671980582699596532889121796143311137556857782504620749762180850714320329576140166442299749303601 : Int) * (31303671762292012311921 : Int) * (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 : Int) = (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521 : Int) * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 * 1629299238554345375098225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P07LogP5 * (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521) (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521 : Int) * 18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 = (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521 : Int) * 18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P07LogP5 * (q11EdgeS005G004082P07LogY ^ 2)) = q11EdgeS005G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07LogY ^ 2) 5 q11EdgeS005G004082P07LogP5 q11EdgeS005G004082P07LogP6 q11EdgeS005G004082P07LogP5_exact hBridge19
def q11EdgeS005G004082P07LogPositive : QI := ⟨((306783381607 : Rat) / 1099511627776), ((38347922705 : Rat) / 137438953472)⟩
theorem q11EdgeS005G004082P07LogPositive_exact : logPos q11EdgeS005G004082P07LogArgument q11EdgeS005G004082P07LogK = q11EdgeS005G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P07LogArgument q11EdgeS005G004082P07LogK q11EdgeS005G004082P07LogDown q11EdgeS005G004082P07LogUp q11EdgeS005G004082P07LogY q11EdgeS005G004082P07LogH0 q11EdgeS005G004082P07LogP6 q11EdgeS005G004082P07LogPositive
    q11EdgeS005G004082P07LogDown_exact q11EdgeS005G004082P07LogUp_exact q11EdgeS005G004082P07LogY_exact q11EdgeS005G004082P07LogH0_exact q11EdgeS005G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07LogDown = N3.frac (726684250727) (549755813888) := by simp only [q11EdgeS005G004082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P07LogUp = N3.frac (1453368501455) (1099511627776) := by simp only [q11EdgeS005G004082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P07LogY = N3.frac (176928436839) (1276440064615) := by simp only [q11EdgeS005G004082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P07LogH0 = N3.frac (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716) (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625) := by simp only [q11EdgeS005G004082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P07LogP6 = N3.frac (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521) (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625) := by simp only [q11EdgeS005G004082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (726684250727 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1276440064615 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1276440064615 ≤ (176928436839 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (176928436839 : Int) * (11556040827499584253107791089863121880759590022843077468796747169064571986591838031160499092669305998392533478467213200716 : Int) * (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) = (2044592239657165486824740805301654332835332012700125999146389274830493179442282769969098477589058114250557195074179297315227835576724 : Int) * 1276440064615 * 11481649174704086791464441549168118599894619187255008756017166956702226815158069931579072388332359149110798285064931640625 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0) = N3.frac (2044592239657165486824740805301654332835332012700125999146389274830493179442282769969098477589058114250557195074179297315227835576724) (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2044592239657165486824740805301654332835332012700125999146389274830493179442282769969098477589058114250557195074179297315227835576724 : Int) * (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) = (4089184479314330973649481610603308665670664025400251998292778549660986358884565539938196955178116228501114390148358594630455671153448 : Int) * 1 * 14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) = N3.frac (4089184479314330973649481610603308665670664025400251998292778549660986358884565539938196955178116228501114390148358594630455671153448) (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (23878418228165822285202522271199967320830589809610671317712320562582569065335015258751878933512836160630447023315631221390851771931948732316523143411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (176928436839 : Int) * (940961136225423711530428888691138487697436165912957731161866982357840691507024603046369671123155600955498028617179479857185237740527521 : Int) * (23878418228165822285202522271199967320830589809610671317712320562582569065335015258751878933512836160630447023315631221390851771931948732316523143411865234375 : Int) = (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 1276440064615 * 18707042257693496603316442016787366743532706336564861161177820056624460300950701100578426968473079496680153665920452271897486934972133769775390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) = N3.frac (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119) (23878418228165822285202522271199967320830589809610671317712320562582569065335015258751878933512836160630447023315631221390851771931948732316523143411865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1276440064615 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (176928436839 : Int) * (176928436839 : Int) * (1629299238554345375098225 : Int) = (31303671762292012311921 : Int) * 1276440064615 * 1276440064615 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) = N3.frac (31303671762292012311921) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082P07LogY ^ 2) = (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogY) := pow_two q11EdgeS005G004082P07LogY
  have hBridge38 : (q11EdgeS005G004082P07LogY ^ 2) = N3.frac (31303671762292012311921) (1629299238554345375098225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1629299238554345375098225 - (31303671762292012311921 : Int) * 1) * (1629299238554345375098225 : Int) = (1597995566792053362786304 : Int) * 1 * 1629299238554345375098225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2)) = N3.frac (1597995566792053362786304) (1629299238554345375098225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (23878418228165822285202522271199967320830589809610671317712320562582569065335015258751878933512836160630447023315631221390851771931948732316523143411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1629299238554345375098225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (23419642977598305983526699741257247690524184662420956155698136006891911291483028280802347311491425055060760714522824669111752317866395622293739929600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1597995566792053362786304 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 1629299238554345375098225 * (23419642977598305983526699741257247690524184662420956155698136006891911291483028280802347311491425055060760714522824669111752317866395622293739929600000000000 : Int) = (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 23878418228165822285202522271199967320830589809610671317712320562582569065335015258751878933512836160630447023315631221390851771931948732316523143411865234375 * (1597995566792053362786304 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))) = N3.frac (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119) (23419642977598305983526699741257247690524184662420956155698136006891911291483028280802347311491425055060760714522824669111752317866395622293739929600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23419642977598305983526699741257247690524184662420956155698136006891911291483028280802347311491425055060760714522824669111752317866395622293739929600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) = (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 1 * 23419642977598305983526699741257247690524184662420956155698136006891911291483028280802347311491425055060760714522824669111752317866395622293739929600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2)))) = N3.frac (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119) (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G004082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G004082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G004082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1453368501455 : Int) * 549755813888 - (726684250727 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1453368501454 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (726684250727 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1453368501454 : Int) = (1 : Int) * 1099511627776 * (726684250727 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) / q11EdgeS005G004082P07LogDown) = N3.frac (1) (1453368501454) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4089184479314330973649481610603308665670664025400251998292778549660986358884565539938196955178116228501114390148358594630455671153448 : Int) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 - (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375) * (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) = (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977 : Int) * 14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) = N3.frac (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977) (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977 : Int) * 1 + (0 : Int) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000) * (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) = (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977 : Int) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogK : Rat) * L2.lo)) = N3.frac (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977) (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4089184479314330973649481610603308665670664025400251998292778549660986358884565539938196955178116228501114390148358594630455671153448 : Int) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 + (166482782958613554011524443659371057299577813222965066709549124473418744083724686204908663345558437934023921005983654112238871075898122569789746119 : Int) * 14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375) * (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) = (653449867007213749996003897524825574112984710877647713814265862232059851147693107732837494457291139295109478363936033480835423237710427008472496748239626843 : Int) * 14655637014446045967601439801495044005147471047570602161012943360262233303254752444903479788344718884386373782782512532829932958984375 * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) = N3.frac (653449867007213749996003897524825574112984710877647713814265862232059851147693107732837494457291139295109478363936033480835423237710427008472496748239626843) (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1453368501454 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((653449867007213749996003897524825574112984710877647713814265862232059851147693107732837494457291139295109478363936033480835423237710427008472496748239626843 : Int) * 1453368501454 + (1 : Int) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000) * (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) = (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843 : Int) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 * 1453368501454 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) / q11EdgeS005G004082P07LogDown)) = N3.frac (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843) (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843 : Int) * 1 + (0 : Int) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000) * (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Int) = (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843 : Int) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) / q11EdgeS005G004082P07LogDown)) + ((q11EdgeS005G004082P07LogK : Rat) * L2.hi)) = N3.frac (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843) (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 : Nat) := by decide +kernel
  have hInt113 : (306783381607 : Int) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 ≤ (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3267249334703103184062792379601078983246181439789082942625399177741201006791628050496738099876638369784430515951632325392209807964074392890566238601618641977 : Int) * 1099511627776 < ((306783381607 : Int)+1) * 11709821488799152991763349870628623845262092331210478077849068003445955645741514140401173655745712527530380357261412334555876158933197811146869964800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogK : Rat) * L2.lo))) = N3.frac (306783381607) 1099511627776 := root129_rdn_cert (306783381607 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 : Nat) := by decide +kernel
  have hInt117 : ((306783381640 : Int)-1) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 < (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (653449867008825154326988674407702012116439019892897358455710280703293835607597789666185365487241513376838440145254512339717540337466323031223482988239626843 : Int) * 1099511627776 ≤ (306783381640 : Int) * 2341964297759830598352669974125724769052418466242095615569813600689191129148302828080234731149142505506076071452282466911175231786639562229373992960000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) / q11EdgeS005G004082P07LogDown)) + ((q11EdgeS005G004082P07LogK : Rat) * L2.hi))) = N3.frac (306783381640) 1099511627776 := root129_rup_cert (306783381640 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082P07LogPositive.lo = N3.frac (306783381607) (1099511627776) := by simp only [q11EdgeS005G004082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082P07LogPositive.hi = N3.frac (38347922705) (137438953472) := by simp only [q11EdgeS005G004082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (306783381607 : Int) * 1099511627776 = (306783381607 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogK : Rat) * L2.lo))) = q11EdgeS005G004082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (306783381640 : Int) * 137438953472 = (38347922705 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P07LogY * q11EdgeS005G004082P07LogP6) / ((1 : Rat) - (q11EdgeS005G004082P07LogY ^ 2))))) + ((q11EdgeS005G004082P07LogUp - q11EdgeS005G004082P07LogDown) / q11EdgeS005G004082P07LogDown)) + ((q11EdgeS005G004082P07LogK : Rat) * L2.hi))) = q11EdgeS005G004082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082P07LogValue : QI := ⟨((306783381607 : Rat) / 1099511627776), ((38347922705 : Rat) / 137438953472)⟩
theorem q11EdgeS005G004082P07LogValue_exact : logI q11EdgeS005G004082P07LogArgument = q11EdgeS005G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P07LogArgument q11EdgeS005G004082P07LogK q11EdgeS005G004082P07LogPositive q11EdgeS005G004082P07LogValue q11EdgeS005G004082P07LogK_exact q11EdgeS005G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07LogArgument = N3.frac (5883970098585189077596226617076931530729) (4451378665771513155220907013864562890625) := by simp only [q11EdgeS005G004082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4451378665771513155220907013864562890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4451378665771513155220907013864562890625 < (5883970098585189077596226617076931530729 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P07LogPositive.lo = N3.frac (306783381607) (1099511627776) := by simp only [q11EdgeS005G004082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P07LogPositive.hi = N3.frac (38347922705) (137438953472) := by simp only [q11EdgeS005G004082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P07LogValue.lo = N3.frac (306783381607) (1099511627776) := by simp only [q11EdgeS005G004082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P07LogValue.hi = N3.frac (38347922705) (137438953472) := by simp only [q11EdgeS005G004082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (306783381607 : Int) * 1099511627776 = (306783381607 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P07LogPositive.lo = q11EdgeS005G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (38347922705 : Int) * 137438953472 = (38347922705 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P07LogPositive.hi = q11EdgeS005G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P07AtanMagnitude : Rat := ((14787561121415648723 : Rat) / 75268174779687500000)
def q11EdgeS005G004082P07AtanReduced : Rat := ((14787561121415648723 : Rat) / 75268174779687500000)
def q11EdgeS005G004082P07AtanRatio : Rat := ((-16117930294024905108 : Rat) / 315860260240165648723)
def q11EdgeS005G004082P07AtanDown : Rat := ((-56106620569 : Rat) / 1099511627776)
def q11EdgeS005G004082P07AtanUp : Rat := ((-7013327571 : Rat) / 137438953472)
def q11EdgeS005G004082P07AtanIndex : Nat := 1
theorem q11EdgeS005G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P07AtanArgument = q11EdgeS005G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P07AtanArgument = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 75268174779687500000 ≤ (14787561121415648723 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P07AtanMagnitude = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14787561121415648723 : Int) * 75268174779687500000 = (14787561121415648723 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P07AtanArgument = q11EdgeS005G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P07AtanMagnitude = q11EdgeS005G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P07AtanMagnitude = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (14787561121415648723 : Int) * 1 ≤ (1 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P07AtanReduced = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14787561121415648723 : Int) * 75268174779687500000 = (14787561121415648723 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P07AtanMagnitude = q11EdgeS005G004082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P07AtanIndex_exact : atIdx q11EdgeS005G004082P07AtanReduced = q11EdgeS005G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P07AtanReduced = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 75268174779687500000 ≤ (14787561121415648723 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (14787561121415648723 : Int) * 8 < (3 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G004082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G004082P07AtanIndex]
theorem q11EdgeS005G004082P07AtanRatio_exact : (q11EdgeS005G004082P07AtanReduced - (q11EdgeS005G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P07AtanReduced * ((q11EdgeS005G004082P07AtanIndex : Rat) / 4)) = q11EdgeS005G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P07AtanReduced = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G004082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G004082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((14787561121415648723 : Int) * 4 - (1 : Int) * 75268174779687500000) * (75268174779687500000 : Int) = (-4029482573506226277 : Int) * 75268174779687500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P07AtanReduced - ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4029482573506226277) (75268174779687500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14787561121415648723 : Int) * (1 : Int) * (301072699118750000000 : Int) = (14787561121415648723 : Int) * 75268174779687500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P07AtanReduced * ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (14787561121415648723) (301072699118750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 301072699118750000000 + (14787561121415648723 : Int) * 1) * (301072699118750000000 : Int) = (315860260240165648723 : Int) * 1 * 301072699118750000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P07AtanReduced * ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (315860260240165648723) (301072699118750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (75268174779687500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (315860260240165648723 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (315860260240165648723 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4029482573506226277 : Int) * 301072699118750000000 * (315860260240165648723 : Int) = (-16117930294024905108 : Int) * 75268174779687500000 * (315860260240165648723 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P07AtanReduced - ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P07AtanReduced * ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16117930294024905108) (315860260240165648723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P07AtanRatio = N3.frac (-16117930294024905108) (315860260240165648723) := by simp only [q11EdgeS005G004082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (315860260240165648723 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (315860260240165648723 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-16117930294024905108 : Int) * 315860260240165648723 = (-16117930294024905108 : Int) * 315860260240165648723 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P07AtanReduced - ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P07AtanReduced * ((q11EdgeS005G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P07AtanDown_exact : rdn q11EdgeS005G004082P07AtanRatio = q11EdgeS005G004082P07AtanDown := by
  have hBridge1 : q11EdgeS005G004082P07AtanRatio = N3.frac (-16117930294024905108) (315860260240165648723) := by simp only [q11EdgeS005G004082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (315860260240165648723 : Nat) := by decide +kernel
  have hInt3 : (-56106620569 : Int) * 315860260240165648723 ≤ (-16117930294024905108 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16117930294024905108 : Int) * 1099511627776 < ((-56106620569 : Int)+1) * 315860260240165648723 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P07AtanRatio) = N3.frac (-56106620569) 1099511627776 := root129_rdn_cert (-56106620569 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56106620569 : Int) * 1099511627776 = (-56106620569 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P07AtanRatio) = q11EdgeS005G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P07AtanUp_exact : rup q11EdgeS005G004082P07AtanRatio = q11EdgeS005G004082P07AtanUp := by
  have hBridge1 : q11EdgeS005G004082P07AtanRatio = N3.frac (-16117930294024905108) (315860260240165648723) := by simp only [q11EdgeS005G004082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (315860260240165648723 : Nat) := by decide +kernel
  have hInt3 : ((-56106620568 : Int)-1) * 315860260240165648723 < (-16117930294024905108 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-16117930294024905108 : Int) * 1099511627776 ≤ (-56106620568 : Int) * 315860260240165648723 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P07AtanRatio) = N3.frac (-56106620568) 1099511627776 := root129_rup_cert (-56106620568 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P07AtanUp = N3.frac (-7013327571) (137438953472) := by simp only [q11EdgeS005G004082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56106620568 : Int) * 137438953472 = (-7013327571 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P07AtanRatio) = q11EdgeS005G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P07AtanH0 : Rat := ((8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G004082P07AtanH1 : Rat := ((2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G004082P07AtanH2 : Rat := ((1222152252910628526388752515211255547894235762963725067060321292925234583893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082P07AtanH3 : Rat := ((144396252005094950111343600359547012922845384366175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082P07AtanH4 : Rat := ((13269852439915857316814087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P07AtanP1 : Rat := ((3147952871673733883761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082P07AtanP2 : Rat := ((9909607282278907668804757801789680659505121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082P07AtanP3 : Rat := ((31194976701408833019593911155120030348897045678372724011598240081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082P07AtanP4 : Rat := ((98200316488995158455664333785440768660024586393738153608030393392394284849564625224641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082P07AtanP5 : Rat := ((309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082P07AtanP6 : Rat := ((973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082P07AtanH6_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 6 0 = q11EdgeS005G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P07AtanH5_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 5 1 = q11EdgeS005G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3147952871673733883761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH6)) = q11EdgeS005G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 5 0 q11EdgeS005G004082P07AtanH6 q11EdgeS005G004082P07AtanH5 q11EdgeS005G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b04a140facb4e98 : q11EdgeS005G004082P07AtanH4 = N3.frac (13269852439915857316814087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanH4_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 4 2 = q11EdgeS005G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH4 = N3.frac (13269852439915857316814087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b04a140facb4e98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3147952871673733883761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3147952871673733883761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH5) = N3.frac (-3147952871673733883761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3147952871673733883761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269852439915857316814087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH5)) = N3.frac (13269852439915857316814087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269852439915857316814087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269852439915857316814087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH5)) = q11EdgeS005G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 4 1 q11EdgeS005G004082P07AtanH5 q11EdgeS005G004082P07AtanH4 q11EdgeS005G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6334c09aabcd333f : q11EdgeS005G004082P07AtanH3 = N3.frac (144396252005094950111343600359547012922845384366175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanH3_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 3 3 = q11EdgeS005G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH3 = N3.frac (144396252005094950111343600359547012922845384366175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6334c09aabcd333f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH4 = N3.frac (13269852439915857316814087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b04a140facb4e98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3147952871673733883761 : Int) * (13269852439915857316814087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41772870094919827260171154195000860441705341207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH4) = N3.frac (-41772870094919827260171154195000860441705341207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41772870094919827260171154195000860441705341207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144396252005094950111343600359547012922845384366175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH4)) = N3.frac (144396252005094950111343600359547012922845384366175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144396252005094950111343600359547012922845384366175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144396252005094950111343600359547012922845384366175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH4)) = q11EdgeS005G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 3 2 q11EdgeS005G004082P07AtanH4 q11EdgeS005G004082P07AtanH3 q11EdgeS005G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_978afeccff326a16 : q11EdgeS005G004082P07AtanH2 = N3.frac (1222152252910628526388752515211255547894235762963725067060321292925234583893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanH2_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 2 4 = q11EdgeS005G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH2 = N3.frac (1222152252910628526388752515211255547894235762963725067060321292925234583893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_978afeccff326a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH3 = N3.frac (144396252005094950111343600359547012922845384366175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6334c09aabcd333f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3147952871673733883761 : Int) * (144396252005094950111343600359547012922845384366175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-454552596158362802494530560717396714842115514215774183590360914110184175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH3) = N3.frac (-454552596158362802494530560717396714842115514215774183590360914110184175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-454552596158362802494530560717396714842115514215774183590360914110184175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222152252910628526388752515211255547894235762963725067060321292925234583893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH3)) = N3.frac (1222152252910628526388752515211255547894235762963725067060321292925234583893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222152252910628526388752515211255547894235762963725067060321292925234583893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222152252910628526388752515211255547894235762963725067060321292925234583893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH3)) = q11EdgeS005G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 2 3 q11EdgeS005G004082P07AtanH3 q11EdgeS005G004082P07AtanH2 q11EdgeS005G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f754c8801d4f9bac : q11EdgeS005G004082P07AtanH1 = N3.frac (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanH1_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 1 5 = q11EdgeS005G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH1 = N3.frac (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f754c8801d4f9bac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH2 = N3.frac (1222152252910628526388752515211255547894235762963725067060321292925234583893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_978afeccff326a16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3147952871673733883761 : Int) * (1222152252910628526388752515211255547894235762963725067060321292925234583893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3847277694172536559960706415887193581689473904036375199553737437436804632657462935611223664861573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH2) = N3.frac (-3847277694172536559960706415887193581689473904036375199553737437436804632657462935611223664861573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3847277694172536559960706415887193581689473904036375199553737437436804632657462935611223664861573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH2)) = N3.frac (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH2)) = q11EdgeS005G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 1 4 q11EdgeS005G004082P07AtanH2 q11EdgeS005G004082P07AtanH1 q11EdgeS005G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0c526c4405fbe3f7 : q11EdgeS005G004082P07AtanH0 = N3.frac (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanH0_exact : hsum (-q11EdgeS005G004082P07AtanDown ^ 2) 0 6 = q11EdgeS005G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge8 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (-3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P07AtanH0 = N3.frac (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c526c4405fbe3f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P07AtanH1 = N3.frac (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f754c8801d4f9bac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3147952871673733883761 : Int) * (2463217748794478608606289364209945498784434249417897574089279319597226978643982372340909986746883707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7754093385875288985354585261490813352372140819843977938531747130541487629606759286451616632581288186229661794980922782027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH1) = N3.frac (-7754093385875288985354585261490813352372140819843977938531747130541487629606759286451616632581288186229661794980922782027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7754093385875288985354585261490813352372140819843977938531747130541487629606759286451616632581288186229661794980922782027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH1)) = N3.frac (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P07AtanDown ^ 2)) * q11EdgeS005G004082P07AtanH1)) = q11EdgeS005G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P07AtanDown ^ 2) 0 5 q11EdgeS005G004082P07AtanH1 q11EdgeS005G004082P07AtanH0 q11EdgeS005G004082P07AtanH1_exact hBridge33
theorem q11EdgeS005G004082P07AtanP0_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9fb58abab5e695c3 : q11EdgeS005G004082P07AtanP1 = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP1_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP1 = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb58abab5e695c3
  have hBridge2 : q11EdgeS005G004082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP0 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3147952871673733883761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3147952871673733883761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP0 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 0 q11EdgeS005G004082P07AtanP0 q11EdgeS005G004082P07AtanP1 q11EdgeS005G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fad4382201e53c4a : q11EdgeS005G004082P07AtanP2 = N3.frac (9909607282278907668804757801789680659505121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP2_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP2 = N3.frac (9909607282278907668804757801789680659505121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fad4382201e53c4a
  have hBridge2 : q11EdgeS005G004082P07AtanP1 = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9fb58abab5e695c3
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3147952871673733883761 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9909607282278907668804757801789680659505121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP1 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (9909607282278907668804757801789680659505121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9909607282278907668804757801789680659505121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9909607282278907668804757801789680659505121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP1 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 1 q11EdgeS005G004082P07AtanP1 q11EdgeS005G004082P07AtanP2 q11EdgeS005G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe0049c9625b34b0 : q11EdgeS005G004082P07AtanP3 = N3.frac (31194976701408833019593911155120030348897045678372724011598240081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP3_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP3 = N3.frac (31194976701408833019593911155120030348897045678372724011598240081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe0049c9625b34b0
  have hBridge2 : q11EdgeS005G004082P07AtanP2 = N3.frac (9909607282278907668804757801789680659505121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fad4382201e53c4a
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9909607282278907668804757801789680659505121 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31194976701408833019593911155120030348897045678372724011598240081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP2 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (31194976701408833019593911155120030348897045678372724011598240081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31194976701408833019593911155120030348897045678372724011598240081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31194976701408833019593911155120030348897045678372724011598240081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP2 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 2 q11EdgeS005G004082P07AtanP2 q11EdgeS005G004082P07AtanP3 q11EdgeS005G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a710271caeaf3ea : q11EdgeS005G004082P07AtanP4 = N3.frac (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP4_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP4 = N3.frac (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a710271caeaf3ea
  have hBridge2 : q11EdgeS005G004082P07AtanP3 = N3.frac (31194976701408833019593911155120030348897045678372724011598240081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe0049c9625b34b0
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31194976701408833019593911155120030348897045678372724011598240081 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP3 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP3 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 3 q11EdgeS005G004082P07AtanP3 q11EdgeS005G004082P07AtanP4 q11EdgeS005G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3748ccd3a7dde8e9 : q11EdgeS005G004082P07AtanP5 = N3.frac (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP5_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP5 = N3.frac (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3748ccd3a7dde8e9
  have hBridge2 : q11EdgeS005G004082P07AtanP4 = N3.frac (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a710271caeaf3ea
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98200316488995158455664333785440768660024586393738153608030393392394284849564625224641 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP4 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP4 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 4 q11EdgeS005G004082P07AtanP4 q11EdgeS005G004082P07AtanP5 q11EdgeS005G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b3d3f9f539656242 : q11EdgeS005G004082P07AtanP6 = N3.frac (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanP6_exact : (q11EdgeS005G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P07AtanP6 = N3.frac (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b3d3f9f539656242
  have hBridge2 : q11EdgeS005G004082P07AtanP5 = N3.frac (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3748ccd3a7dde8e9
  have hBridge3 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56106620569 : Int) * (-56106620569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3147952871673733883761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P07AtanDown ^ 2) = (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanDown) := pow_two q11EdgeS005G004082P07AtanDown
  have hBridge10 : (q11EdgeS005G004082P07AtanDown ^ 2) = N3.frac (3147952871673733883761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309129968290801829580298541474840896234404875615299053489439168896070530374165238646264952476866808006954801 : Int) * (3147952871673733883761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P07AtanP5 * (q11EdgeS005G004082P07AtanDown ^ 2)) = N3.frac (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P07AtanP5 * (q11EdgeS005G004082P07AtanDown ^ 2)) = q11EdgeS005G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P07AtanDown ^ 2) 5 q11EdgeS005G004082P07AtanP5 q11EdgeS005G004082P07AtanP6 q11EdgeS005G004082P07AtanP5_exact hBridge19
def q11EdgeS005G004082P07AtanSeries : QI := ⟨((-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121 : Rat) / (45045 * 2 ^ 520)), ((-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G004082P07AtanShifted : QI := ⟨((2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082P07AtanPositive : QI := ⟨((2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082P07AtanValue : QI := ⟨((106649445653 : Rat) / 549755813888), ((53324722827 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c41d9ca5b9492171 : q11EdgeS005G004082P07AtanSeries.lo = N3.frac (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6794de3a0ddd3b2 : q11EdgeS005G004082P07AtanSeries.hi = N3.frac (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanSeries_exact : atser q11EdgeS005G004082P07AtanRatio = q11EdgeS005G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P07AtanRatio q11EdgeS005G004082P07AtanDown q11EdgeS005G004082P07AtanUp q11EdgeS005G004082P07AtanH0 q11EdgeS005G004082P07AtanP6 q11EdgeS005G004082P07AtanSeries
    q11EdgeS005G004082P07AtanDown_exact q11EdgeS005G004082P07AtanUp_exact q11EdgeS005G004082P07AtanH0_exact q11EdgeS005G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07AtanDown = N3.frac (-56106620569) (1099511627776) := by simp only [q11EdgeS005G004082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P07AtanUp = N3.frac (-7013327571) (137438953472) := by simp only [q11EdgeS005G004082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P07AtanH0 = N3.frac (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0c526c4405fbe3f7
  have hBridge7 : q11EdgeS005G004082P07AtanP6 = N3.frac (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b3d3f9f539656242
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-56106620569 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56106620569 : Int) * (8939741734185262974172405345728945331200058431333415494019702923282802522658747980105269532483096297739174829090589141765813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-501578697464786606043375593522881200418185715837453283853789160526728317021770397988361518336505104383540534662941108305725820646807597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) = N3.frac (-501578697464786606043375593522881200418185715837453283853789160526728317021770397988361518336505104383540534662941108305725820646807597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082P07AtanDown) = N3.frac (56106620569) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56106620569) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56106620569 : Int) * (973126571401439916442830214368776962526996211059138144032472155763146257167951796625675373307740925838956724842420460976514886561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) = N3.frac (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat)) = N3.frac (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-501578697464786606043375593522881200418185715837453283853789160526728317021770397988361518336505104383540534662941108305725820646807597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) - (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat))) = N3.frac (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-501578697464786606043375593522881200418185715837453283853789160526728317021770397988361518336505104383540534662941108305725820646807597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (54598843307232475972108939018077900877090507833195705467384786858460313684574767960158622693544850596599112959544621119571391960258104273209 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7882828693140118349989591208709608454425079650309738971598459841253476004994761965558588880795234624518506578748222916689737138062933321163345687333162128378751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) + (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat))) = N3.frac (-7882828693140118349989591208709608454425079650309738971598459841253476004994761965558588880795234624518506578748222916689737138062933321163345687333162128378751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7013327571 : Int) * 1099511627776 - (-56106620569 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082P07AtanUp - q11EdgeS005G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7882828693140118349989591208709608454425079650309738971598459841253476004994761965558588880795234624518506578748222916689737138062933321163345687333162128378751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) + (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P07AtanUp - q11EdgeS005G004082P07AtanDown)) = N3.frac (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082P07AtanSeries.lo = N3.frac (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41d9ca5b9492171
  have hBridge53 : q11EdgeS005G004082P07AtanSeries.hi = N3.frac (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6794de3a0ddd3b2
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) - (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat))) = q11EdgeS005G004082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082P07AtanDown * q11EdgeS005G004082P07AtanH0) + (((-q11EdgeS005G004082P07AtanDown) * q11EdgeS005G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P07AtanUp - q11EdgeS005G004082P07AtanDown)) = q11EdgeS005G004082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_eb3bcda97b48688c : q11EdgeS005G004082P07AtanShifted.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4fd414457865a15 : q11EdgeS005G004082P07AtanShifted.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanShifted_exact : atanS q11EdgeS005G004082P07AtanReduced = q11EdgeS005G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P07AtanReduced q11EdgeS005G004082P07AtanRatio q11EdgeS005G004082P07AtanIndex q11EdgeS005G004082P07AtanSeries q11EdgeS005G004082P07AtanShifted
    q11EdgeS005G004082P07AtanIndex_exact q11EdgeS005G004082P07AtanRatio_exact q11EdgeS005G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P07AtanSeries.lo = N3.frac (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c41d9ca5b9492171
  have hBridge9 : q11EdgeS005G004082P07AtanSeries.hi = N3.frac (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6794de3a0ddd3b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7882828693140118728359575327830666941140027045589592049835679125299714893971334894688562714898376588417761845014037551121589947707157679793091971921824741717121 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G004082P07AtanSeries.lo) = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7882828692999499186540607338647024407209046474067293368262116215763025279748437095583452538436915436106011582907328512577373376734607867098872146521540287400831 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G004082P07AtanSeries.hi) = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P07AtanShifted.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb3bcda97b48688c
  have hBridge21 : q11EdgeS005G004082P07AtanShifted.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fd414457865a15
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G004082P07AtanSeries.lo) = q11EdgeS005G004082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G004082P07AtanSeries.hi) = q11EdgeS005G004082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fdba8fc84997154c : q11EdgeS005G004082P07AtanPositive.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1995f8bf5389ff35 : q11EdgeS005G004082P07AtanPositive.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P07AtanPositive_exact : atanP q11EdgeS005G004082P07AtanMagnitude = q11EdgeS005G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P07AtanMagnitude q11EdgeS005G004082P07AtanReduced q11EdgeS005G004082P07AtanShifted q11EdgeS005G004082P07AtanPositive
    q11EdgeS005G004082P07AtanReduced_exact q11EdgeS005G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07AtanMagnitude = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (14787561121415648723 : Int) * 1 ≤ (1 : Int) * 75268174779687500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P07AtanShifted.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb3bcda97b48688c
  have hBridge10 : q11EdgeS005G004082P07AtanShifted.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4fd414457865a15
  have hBridge11 : q11EdgeS005G004082P07AtanPositive.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdba8fc84997154c
  have hBridge12 : q11EdgeS005G004082P07AtanPositive.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1995f8bf5389ff35
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P07AtanShifted.lo = q11EdgeS005G004082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P07AtanShifted.hi = q11EdgeS005G004082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P07AtanValue_exact : atanI q11EdgeS005G004082P07AtanArgument = q11EdgeS005G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P07AtanArgument q11EdgeS005G004082P07AtanMagnitude q11EdgeS005G004082P07AtanPositive q11EdgeS005G004082P07AtanValue
    q11EdgeS005G004082P07AtanMagnitude_exact q11EdgeS005G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07AtanArgument = N3.frac (14787561121415648723) (75268174779687500000) := by simp only [q11EdgeS005G004082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (75268174779687500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 75268174779687500000 ≤ (14787561121415648723 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P07AtanPositive.lo = N3.frac (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdba8fc84997154c
  have hBridge10 : q11EdgeS005G004082P07AtanPositive.hi = N3.frac (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1995f8bf5389ff35
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (213298891306 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11404148445929058173463990790857493787395707073094856432067871968781328985583841740652344678716145807395276981676935918034729026816021978016479421822532762116075137647062810624 rfl
  have hInt13 : (2860442319884702397476197245890125652917676630654897404204141257987868466730165139563529859960701743055340416331695677358405445306337001089767391316764187406783937616743128399 : Int) * 1099511627776 < ((213298891306 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3340839547339112880010422198502426593764157023306128912159613998807705700321014791819345452165889468490892086975658421826290105294918774992238930703811429883924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P07AtanPositive.lo) = N3.frac (213298891306) 1099511627776 := root129_rdn_cert (213298891306 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((213298891308 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11404188153322076442644018137610874915286837662907582301900344451614988122051021858921510851442084848277523778729295077702860929602492604015786782930621044727606546583789764607 rfl
  have hInt17 : (2860442319898112922047443660054118138778724403350145058074291311263133665093380720086460288385308883518178680903868248442730175542312177704958086635914319637240041619159098033 : Int) * 1099511627776 ≤ (213298891308 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3340799839946094610830394851749045465873026433493403042327141515974046563853834673550179279439950427608645289923299262158158202508448148992931569595723147272393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS005G004082P07AtanPositive.hi) = N3.frac (213298891308) 1099511627776 := root129_rup_cert (213298891308 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P07AtanValue.lo = N3.frac (106649445653) (549755813888) := by simp only [q11EdgeS005G004082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P07AtanValue.hi = N3.frac (53324722827) (274877906944) := by simp only [q11EdgeS005G004082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (213298891306 : Int) * 549755813888 = (106649445653 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P07AtanPositive.lo) = q11EdgeS005G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (213298891308 : Int) * 274877906944 = (53324722827 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P07AtanPositive.hi) = q11EdgeS005G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P07 : EV := ⟨⟨((30933056055 : Rat) / 1099511627776), ((15466528031 : Rat) / 549755813888)⟩, ⟨((306783381607 : Rat) / 2199023255552), ((38347922705 : Rat) / 274877906944)⟩, ⟨((106649445653 : Rat) / 549755813888), ((53324722827 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G004082P07AtU_exact : edge q11EdgeS005G004082P07U q11EdgeS005G004082Y = q11EdgeS005G004082P07 := by
  refine q11Edge082_exact q11EdgeS005G004082P07U q11EdgeS005G004082Y q11EdgeS005G004082P07LogArgument q11EdgeS005G004082P07AtanArgument q11EdgeS005G004082P07LogValue q11EdgeS005G004082P07AtanValue q11EdgeS005G004082P07
    q11EdgeS005G004082P07LogArgument_exact q11EdgeS005G004082P07AtanArgument_exact q11EdgeS005G004082P07LogValue_exact q11EdgeS005G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P07U = N3.frac (14787561121415648723) (66718653057233650625) := by simp only [q11EdgeS005G004082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (66718653057233650625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 66718653057233650625 ≤ (14787561121415648723 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P07LogValue.lo = N3.frac (306783381607) (1099511627776) := by simp only [q11EdgeS005G004082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P07LogValue.hi = N3.frac (38347922705) (137438953472) := by simp only [q11EdgeS005G004082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (306783381607 : Int) * (2199023255552 : Int) = (306783381607 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) = N3.frac (306783381607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (38347922705 : Int) * (274877906944 : Int) = (38347922705 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) = N3.frac (38347922705) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P07AtanValue.lo = N3.frac (106649445653) (549755813888) := by simp only [q11EdgeS005G004082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P07AtanValue.hi = N3.frac (53324722827) (274877906944) := by simp only [q11EdgeS005G004082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((306783381607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1892239873945 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1892239873945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14787561121415648723 : Int) * (-1892239873945 : Int) * (29343173930392468036102651904000 : Int) = (-5596322558468305995911984044447 : Int) * 66718653057233650625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5596322558468305995911984044447) (29343173930392468036102651904000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (106649445653 : Int) * (1833948370649529252256415744 : Int) = (401365455778339363978671875 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.lo) = N3.frac (401365455778339363978671875) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (29343173930392468036102651904000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5596322558468305995911984044447 : Int) * 1833948370649529252256415744 + (401365455778339363978671875 : Int) * 29343173930392468036102651904000) * (29343173930392468036102651904000 : Int) = (825524733985123827746765955553 : Int) * 29343173930392468036102651904000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.lo)) = N3.frac (825524733985123827746765955553) (29343173930392468036102651904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((38347922705 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-236529984239 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-236529984239) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (66718653057233650625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18339483706495292522564157440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (14787561121415648723 : Int) * (-236529984239 : Int) * (18339483706495292522564157440000 : Int) = (-3497701598981692557819150476797 : Int) * 66718653057233650625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-3497701598981692557819150476797) (18339483706495292522564157440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (53324722827 : Int) * (916974185324764626128207872 : Int) = (200682727891051386358828125 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.hi) = N3.frac (200682727891051386358828125) (916974185324764626128207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18339483706495292522564157440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (18339483706495292522564157440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3497701598981692557819150476797 : Int) * 916974185324764626128207872 + (200682727891051386358828125 : Int) * 18339483706495292522564157440000) * (18339483706495292522564157440000 : Int) = (515952958839335169357412023203 : Int) * 18339483706495292522564157440000 * 916974185324764626128207872 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.hi)) = N3.frac (515952958839335169357412023203) (18339483706495292522564157440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (29343173930392468036102651904000 : Nat) := by decide +kernel
  have hInt79 : (30933056055 : Int) * 29343173930392468036102651904000 ≤ (825524733985123827746765955553 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (825524733985123827746765955553 : Int) * 1099511627776 < ((30933056055 : Int)+1) * 29343173930392468036102651904000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.lo))) = N3.frac (30933056055) 1099511627776 := root129_rdn_cert (30933056055 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18339483706495292522564157440000 : Nat) := by decide +kernel
  have hInt83 : ((30933056062 : Int)-1) * 18339483706495292522564157440000 < (515952958839335169357412023203 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (515952958839335169357412023203 : Int) * 1099511627776 ≤ (30933056062 : Int) * 18339483706495292522564157440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.hi))) = N3.frac (30933056062) 1099511627776 := root129_rup_cert (30933056062 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P07.g.lo = N3.frac (30933056055) (1099511627776) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (30933056055 : Int) * 1099511627776 = (30933056055 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.lo))) = q11EdgeS005G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P07.g.hi = N3.frac (15466528031) (549755813888) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (30933056062 : Int) * 549755813888 = (15466528031 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P07AtanValue.hi))) = q11EdgeS005G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P07.l.lo = N3.frac (306783381607) (2199023255552) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (306783381607 : Int) * 2199023255552 = (306783381607 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.lo) = q11EdgeS005G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P07.l.hi = N3.frac (38347922705) (274877906944) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (38347922705 : Int) * 274877906944 = (38347922705 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P07LogValue.hi) = q11EdgeS005G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P07.a.lo = N3.frac (106649445653) (549755813888) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (106649445653 : Int) * 549755813888 = (106649445653 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P07AtanValue.lo = q11EdgeS005G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P07.a.hi = N3.frac (53324722827) (274877906944) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (53324722827 : Int) * 274877906944 = (53324722827 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P07AtanValue.hi = q11EdgeS005G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P07_exact : edge (q11EdgeS005G004082X - pinnedEdge 7) q11EdgeS005G004082Y = q11EdgeS005G004082P07 := by
  rw [q11EdgeS005G004082P07U_exact]
  exact q11EdgeS005G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
