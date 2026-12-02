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

def q11EdgeS005G004082P00U : Rat := ((585331060371960744159 : Rat) / 533749224457869205000)
def q11EdgeS005G004082P00LogArgument : Rat := ((705191530854761421558713602275317052617281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082P00AtanArgument : Rat := ((585331060371960744159 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082P00U_exact : q11EdgeS005G004082X - pinnedEdge 0 = q11EdgeS005G004082P00U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (8 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (585331060371960744159 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 0) = N3.frac (585331060371960744159) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P00U = N3.frac (585331060371960744159) (533749224457869205000) := by simp only [q11EdgeS005G004082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (585331060371960744159 : Int) * 533749224457869205000 = (585331060371960744159 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 0) = q11EdgeS005G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P00LogArgument_exact : q11EdgeS005G004082P00U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P00LogArgument := by
  have hBridge1 : q11EdgeS005G004082P00U = N3.frac (585331060371960744159) (533749224457869205000) := by simp only [q11EdgeS005G004082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585331060371960744159 : Int) * (585331060371960744159 : Int) * (284888234609376841934138048887332025000000 : Int) = (342612450236163953452307352275317052617281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00U * q11EdgeS005G004082P00U) = N3.frac (342612450236163953452307352275317052617281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00U ^ 2) = (q11EdgeS005G004082P00U * q11EdgeS005G004082P00U) := pow_two q11EdgeS005G004082P00U
  have hBridge8 : (q11EdgeS005G004082P00U ^ 2) = N3.frac (342612450236163953452307352275317052617281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((342612450236163953452307352275317052617281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P00U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P00LogArgument = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 = (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P00U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P00AtanArgument_exact : q11EdgeS005G004082P00U / q11EdgeS005G004082Y = q11EdgeS005G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P00U = N3.frac (585331060371960744159) (533749224457869205000) := by simp only [q11EdgeS005G004082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (585331060371960744159 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (585331060371960744159 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00U / q11EdgeS005G004082Y) = N3.frac (585331060371960744159) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P00AtanArgument = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (585331060371960744159 : Int) * 602145398237500000000 = (585331060371960744159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P00U / q11EdgeS005G004082Y) = q11EdgeS005G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P00LogK : Int := 1
def q11EdgeS005G004082P00LogDown : Rat := ((1360825393591 : Rat) / 1099511627776)
def q11EdgeS005G004082P00LogUp : Rat := ((170103174199 : Rat) / 137438953472)
def q11EdgeS005G004082P00LogY : Rat := ((261313765815 : Rat) / 2460337021367)
theorem q11EdgeS005G004082P00LogK_exact : logRed q11EdgeS005G004082P00LogArgument = q11EdgeS005G004082P00LogK := by
  have hBridge1 : q11EdgeS005G004082P00LogArgument = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (118482257022064013201067065929271931389121 : Int) * 705191530854761421558713602275317052617281 + (-293282326393996214725366579766721712660124 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P00LogArgument.num = (705191530854761421558713602275317052617281 : Int) ∧ q11EdgeS005G004082P00LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (118482257022064013201067065929271931389121) (-293282326393996214725366579766721712660124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 705191530854761421558713602275317052617281 := by decide +kernel
  have hInt6 : (705191530854761421558713602275317052617281 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 705191530854761421558713602275317052617281 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (705191530854761421558713602275317052617281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P00LogArgument / pow2z (2 : Int)) = N3.frac (705191530854761421558713602275317052617281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (705191530854761421558713602275317052617281 : Int) * 3 ≤ (4 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (705191530854761421558713602275317052617281 : Int) * 3 < (2 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G004082P00LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 705191530854761421558713602275317052617281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G004082P00LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS005G004082P00LogDown_exact : rdn (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK) = q11EdgeS005G004082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogArgument = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (705191530854761421558713602275317052617281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK) = N3.frac (705191530854761421558713602275317052617281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : (1360825393591 : Int) * 569776469218753683868276097774664050000000 ≤ (705191530854761421558713602275317052617281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (705191530854761421558713602275317052617281 : Int) * 1099511627776 < ((1360825393591 : Int)+1) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK)) = N3.frac (1360825393591) 1099511627776 := root129_rdn_cert (1360825393591 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P00LogDown = N3.frac (1360825393591) (1099511627776) := by simp only [q11EdgeS005G004082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360825393591 : Int) * 1099511627776 = (1360825393591 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK)) = q11EdgeS005G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P00LogUp_exact : rup (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK) = q11EdgeS005G004082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogArgument = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (705191530854761421558713602275317052617281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (705191530854761421558713602275317052617281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK) = N3.frac (705191530854761421558713602275317052617281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : ((1360825393592 : Int)-1) * 569776469218753683868276097774664050000000 < (705191530854761421558713602275317052617281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (705191530854761421558713602275317052617281 : Int) * 1099511627776 ≤ (1360825393592 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK)) = N3.frac (1360825393592) 1099511627776 := root129_rup_cert (1360825393592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P00LogUp = N3.frac (170103174199) (137438953472) := by simp only [q11EdgeS005G004082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360825393592 : Int) * 137438953472 = (170103174199 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P00LogArgument / pow2z q11EdgeS005G004082P00LogK)) = q11EdgeS005G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P00LogY_exact : logCoordinate q11EdgeS005G004082P00LogDown = q11EdgeS005G004082P00LogY := by
  have hBridge1 : q11EdgeS005G004082P00LogDown = N3.frac (1360825393591) (1099511627776) := by simp only [q11EdgeS005G004082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1360825393591 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (261313765815 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P00LogDown - (1 : Rat)) = N3.frac (261313765815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1360825393591 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2460337021367 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P00LogDown + (1 : Rat)) = N3.frac (2460337021367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (261313765815 : Int) * 1099511627776 * (2460337021367 : Int) = (261313765815 : Int) * 1099511627776 * (2460337021367 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P00LogDown - (1 : Rat)) / (q11EdgeS005G004082P00LogDown + (1 : Rat))) = N3.frac (261313765815) (2460337021367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P00LogDown = ((q11EdgeS005G004082P00LogDown - (1 : Rat)) / (q11EdgeS005G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P00LogDown = N3.frac (261313765815) (2460337021367) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (261313765815 : Int) * 2460337021367 = (261313765815 : Int) * 2460337021367 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P00LogDown = q11EdgeS005G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P00LogH0 : Rat := ((628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348 : Rat) / 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573)
def q11EdgeS005G004082P00LogH1 : Rat := ((104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837 : Rat) / 310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271)
def q11EdgeS005G004082P00LogH2 : Rat := ((17217672147097514027577623315164874617438897930448215180384631730114359701088 : Rat) / 85394193100646330118793318298776868950371460731617242784544870799815086606065)
def q11EdgeS005G004082P00LogH3 : Rat := ((406630335793315320023400397760151307161122814324631 : Rat) / 2821429037090450017221071062475803654272985874641517)
def q11EdgeS005G004082P00LogH4 : Rat := ((67200404803639209923563604 : Rat) / 599272567612195139640320211)
def q11EdgeS005G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P00LogP1 : Rat := ((68284884204416662614225 : Rat) / 6053258258709041814548689)
def q11EdgeS005G004082P00LogP2 : Rat := ((4662825410810592230345153704137892811172350625 : Rat) / 36641935546629221002871052759426021484064751618721)
def q11EdgeS005G004082P00LogP3 : Rat := ((318400493242612845251124016574653771375893536533197933398450812640625 : Rat) / 221803098962717740568294333243576282987977820082122708531285378700818406769)
def q11EdgeS005G004082P00LogP4 : Rat := ((21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625 : Rat) / 1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841)
def q11EdgeS005G004082P00LogP5 : Rat := ((1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625 : Rat) / 8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449)
def q11EdgeS005G004082P00LogP6 : Rat := ((101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625 : Rat) / 49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361)
theorem q11EdgeS005G004082P00LogH6_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 6 0 = q11EdgeS005G004082P00LogH6 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P00LogH5_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 5 1 = q11EdgeS005G004082P00LogH5 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6053258258709041814548689 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH6)) = q11EdgeS005G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 5 0 q11EdgeS005G004082P00LogH6 q11EdgeS005G004082P00LogH5 q11EdgeS005G004082P00LogH6_exact hBridge32
theorem q11EdgeS005G004082P00LogH4_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 4 2 = q11EdgeS005G004082P00LogH4 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH4 = N3.frac (67200404803639209923563604) (599272567612195139640320211) := by simp only [q11EdgeS005G004082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66585840845799459960035579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (1 : Int) * (66585840845799459960035579 : Int) = (68284884204416662614225 : Int) * 6053258258709041814548689 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH5) = N3.frac (68284884204416662614225) (66585840845799459960035579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66585840845799459960035579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (599272567612195139640320211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66585840845799459960035579 + (68284884204416662614225 : Int) * 9) * (599272567612195139640320211 : Int) = (67200404803639209923563604 : Int) * 9 * 66585840845799459960035579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH5)) = N3.frac (67200404803639209923563604) (599272567612195139640320211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (599272567612195139640320211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (599272567612195139640320211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67200404803639209923563604 : Int) * 599272567612195139640320211 = (67200404803639209923563604 : Int) * 599272567612195139640320211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH5)) = q11EdgeS005G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 4 1 q11EdgeS005G004082P00LogH5 q11EdgeS005G004082P00LogH4 q11EdgeS005G004082P00LogH5_exact hBridge32
theorem q11EdgeS005G004082P00LogH3_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 3 3 = q11EdgeS005G004082P00LogH3 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH3 = N3.frac (406630335793315320023400397760151307161122814324631) (2821429037090450017221071062475803654272985874641517) := by simp only [q11EdgeS005G004082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH4 = N3.frac (67200404803639209923563604) (599272567612195139640320211) := by simp only [q11EdgeS005G004082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (599272567612195139640320211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (403061291012921431031581580353686236324712267805931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (67200404803639209923563604 : Int) * (403061291012921431031581580353686236324712267805931 : Int) = (509863540056269855974116772352152976630078074100 : Int) * 6053258258709041814548689 * 599272567612195139640320211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH4) = N3.frac (509863540056269855974116772352152976630078074100) (403061291012921431031581580353686236324712267805931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (403061291012921431031581580353686236324712267805931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2821429037090450017221071062475803654272985874641517 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 403061291012921431031581580353686236324712267805931 + (509863540056269855974116772352152976630078074100 : Int) * 7) * (2821429037090450017221071062475803654272985874641517 : Int) = (406630335793315320023400397760151307161122814324631 : Int) * 7 * 403061291012921431031581580353686236324712267805931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH4)) = N3.frac (406630335793315320023400397760151307161122814324631) (2821429037090450017221071062475803654272985874641517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2821429037090450017221071062475803654272985874641517 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2821429037090450017221071062475803654272985874641517 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (406630335793315320023400397760151307161122814324631 : Int) * 2821429037090450017221071062475803654272985874641517 = (406630335793315320023400397760151307161122814324631 : Int) * 2821429037090450017221071062475803654272985874641517 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH4)) = q11EdgeS005G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 3 2 q11EdgeS005G004082P00LogH4 q11EdgeS005G004082P00LogH3 q11EdgeS005G004082P00LogH4_exact hBridge32
theorem q11EdgeS005G004082P00LogH2_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 2 4 = q11EdgeS005G004082P00LogH2 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH2 = N3.frac (17217672147097514027577623315164874617438897930448215180384631730114359701088) (85394193100646330118793318298776868950371460731617242784544870799815086606065) := by simp only [q11EdgeS005G004082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH3 = N3.frac (406630335793315320023400397760151307161122814324631) (2821429037090450017221071062475803654272985874641517) := by simp only [q11EdgeS005G004082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2821429037090450017221071062475803654272985874641517 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17078838620129266023758663659755373790074292146323448556908974159963017321213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (406630335793315320023400397760151307161122814324631 : Int) * (17078838620129266023758663659755373790074292146323448556908974159963017321213 : Int) = (27766705393649600763791931081900165472921156824953324695131514030268475975 : Int) * 6053258258709041814548689 * 2821429037090450017221071062475803654272985874641517 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH3) = N3.frac (27766705393649600763791931081900165472921156824953324695131514030268475975) (17078838620129266023758663659755373790074292146323448556908974159963017321213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17078838620129266023758663659755373790074292146323448556908974159963017321213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85394193100646330118793318298776868950371460731617242784544870799815086606065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17078838620129266023758663659755373790074292146323448556908974159963017321213 + (27766705393649600763791931081900165472921156824953324695131514030268475975 : Int) * 5) * (85394193100646330118793318298776868950371460731617242784544870799815086606065 : Int) = (17217672147097514027577623315164874617438897930448215180384631730114359701088 : Int) * 5 * 17078838620129266023758663659755373790074292146323448556908974159963017321213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH3)) = N3.frac (17217672147097514027577623315164874617438897930448215180384631730114359701088) (85394193100646330118793318298776868950371460731617242784544870799815086606065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85394193100646330118793318298776868950371460731617242784544870799815086606065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85394193100646330118793318298776868950371460731617242784544870799815086606065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17217672147097514027577623315164874617438897930448215180384631730114359701088 : Int) * 85394193100646330118793318298776868950371460731617242784544870799815086606065 = (17217672147097514027577623315164874617438897930448215180384631730114359701088 : Int) * 85394193100646330118793318298776868950371460731617242784544870799815086606065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH3)) = q11EdgeS005G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 2 3 q11EdgeS005G004082P00LogH3 q11EdgeS005G004082P00LogH2 q11EdgeS005G004082P00LogH3_exact hBridge32
theorem q11EdgeS005G004082P00LogH1_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 1 5 = q11EdgeS005G004082P00LogH1 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH1 = N3.frac (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837) (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271) := by simp only [q11EdgeS005G004082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH2 = N3.frac (17217672147097514027577623315164874617438897930448215180384631730114359701088) (85394193100646330118793318298776868950371460731617242784544870799815086606065) := by simp only [q11EdgeS005G004082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85394193100646330118793318298776868950371460731617242784544870799815086606065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (17217672147097514027577623315164874617438897930448215180384631730114359701088 : Int) * (103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757 : Int) = (235141349766832752071416457927658632338920570394205611479388609087017524492816293317043863131355360 : Int) * 6053258258709041814548689 * 85394193100646330118793318298776868950371460731617242784544870799815086606065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH2) = N3.frac (235141349766832752071416457927658632338920570394205611479388609087017524492816293317043863131355360) (103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757 + (235141349766832752071416457927658632338920570394205611479388609087017524492816293317043863131355360 : Int) * 3) * (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 : Int) = (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837 : Int) * 3 * 103382620926456415311396637577073235479482913801406806903844635467105235510730762924156234211341039757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH2)) = N3.frac (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837) (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837 : Int) * 310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 = (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837 : Int) * 310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH2)) = q11EdgeS005G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 1 4 q11EdgeS005G004082P00LogH2 q11EdgeS005G004082P00LogH1 q11EdgeS005G004082P00LogH2_exact hBridge32
theorem q11EdgeS005G004082P00LogH0_exact : hsum (q11EdgeS005G004082P00LogY ^ 2) 0 6 = q11EdgeS005G004082P00LogH0 := by
  have hBridge1 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge8 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P00LogH0 = N3.frac (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348) (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573) := by simp only [q11EdgeS005G004082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P00LogH1 = N3.frac (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837) (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271) := by simp only [q11EdgeS005G004082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68284884204416662614225 : Int) * (104088044975756913567610886950856211376499675512589423738282801294366288084209211804107365800735105837 : Int) * (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) = (2369213366077891475715304730908049718647647492451651561564223204794807494530399300103819160806264181261447382790925492243775 : Int) * 6053258258709041814548689 * 310147862779369245934189912731219706438448741404220420711533906401315706532192288772468702634023119271 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH1) = N3.frac (2369213366077891475715304730908049718647647492451651561564223204794807494530399300103819160806264181261447382790925492243775) (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 + (2369213366077891475715304730908049718647647492451651561564223204794807494530399300103819160806264181261447382790925492243775 : Int) * 1) * (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) = (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348 : Int) * 1 * 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH1)) = N3.frac (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348) (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348 : Int) * 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 = (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348 : Int) * 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P00LogY ^ 2) * q11EdgeS005G004082P00LogH1)) = q11EdgeS005G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 0 5 q11EdgeS005G004082P00LogH1 q11EdgeS005G004082P00LogH0 q11EdgeS005G004082P00LogH1_exact hBridge32
theorem q11EdgeS005G004082P00LogP0_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P00LogP0 := by
  have hBridge1 : q11EdgeS005G004082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P00LogP1_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P00LogP1 := by
  have hBridge1 : q11EdgeS005G004082P00LogP1 = N3.frac (68284884204416662614225) (6053258258709041814548689) := by simp only [q11EdgeS005G004082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (68284884204416662614225 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 1 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP0 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68284884204416662614225 : Int) * 6053258258709041814548689 = (68284884204416662614225 : Int) * 6053258258709041814548689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP0 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 0 q11EdgeS005G004082P00LogP0 q11EdgeS005G004082P00LogP1 q11EdgeS005G004082P00LogP0_exact hBridge19
theorem q11EdgeS005G004082P00LogP2_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P00LogP2 := by
  have hBridge1 : q11EdgeS005G004082P00LogP2 = N3.frac (4662825410810592230345153704137892811172350625) (36641935546629221002871052759426021484064751618721) := by simp only [q11EdgeS005G004082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP1 = N3.frac (68284884204416662614225) (6053258258709041814548689) := by simp only [q11EdgeS005G004082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36641935546629221002871052759426021484064751618721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68284884204416662614225 : Int) * (68284884204416662614225 : Int) * (36641935546629221002871052759426021484064751618721 : Int) = (4662825410810592230345153704137892811172350625 : Int) * 6053258258709041814548689 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP1 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (4662825410810592230345153704137892811172350625) (36641935546629221002871052759426021484064751618721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36641935546629221002871052759426021484064751618721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36641935546629221002871052759426021484064751618721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4662825410810592230345153704137892811172350625 : Int) * 36641935546629221002871052759426021484064751618721 = (4662825410810592230345153704137892811172350625 : Int) * 36641935546629221002871052759426021484064751618721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP1 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 1 q11EdgeS005G004082P00LogP1 q11EdgeS005G004082P00LogP2 q11EdgeS005G004082P00LogP1_exact hBridge19
theorem q11EdgeS005G004082P00LogP3_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P00LogP3 := by
  have hBridge1 : q11EdgeS005G004082P00LogP3 = N3.frac (318400493242612845251124016574653771375893536533197933398450812640625) (221803098962717740568294333243576282987977820082122708531285378700818406769) := by simp only [q11EdgeS005G004082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP2 = N3.frac (4662825410810592230345153704137892811172350625) (36641935546629221002871052759426021484064751618721) := by simp only [q11EdgeS005G004082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (36641935546629221002871052759426021484064751618721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (221803098962717740568294333243576282987977820082122708531285378700818406769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4662825410810592230345153704137892811172350625 : Int) * (68284884204416662614225 : Int) * (221803098962717740568294333243576282987977820082122708531285378700818406769 : Int) = (318400493242612845251124016574653771375893536533197933398450812640625 : Int) * 36641935546629221002871052759426021484064751618721 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP2 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (318400493242612845251124016574653771375893536533197933398450812640625) (221803098962717740568294333243576282987977820082122708531285378700818406769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221803098962717740568294333243576282987977820082122708531285378700818406769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (221803098962717740568294333243576282987977820082122708531285378700818406769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (318400493242612845251124016574653771375893536533197933398450812640625 : Int) * 221803098962717740568294333243576282987977820082122708531285378700818406769 = (318400493242612845251124016574653771375893536533197933398450812640625 : Int) * 221803098962717740568294333243576282987977820082122708531285378700818406769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP2 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 2 q11EdgeS005G004082P00LogP2 q11EdgeS005G004082P00LogP3 q11EdgeS005G004082P00LogP2_exact hBridge19
theorem q11EdgeS005G004082P00LogP4_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P00LogP4 := by
  have hBridge1 : q11EdgeS005G004082P00LogP4 = N3.frac (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625) (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841) := by simp only [q11EdgeS005G004082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP3 = N3.frac (318400493242612845251124016574653771375893536533197933398450812640625) (221803098962717740568294333243576282987977820082122708531285378700818406769) := by simp only [q11EdgeS005G004082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (221803098962717740568294333243576282987977820082122708531285378700818406769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (318400493242612845251124016574653771375893536533197933398450812640625 : Int) * (68284884204416662614225 : Int) * (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 : Int) = (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625 : Int) * 221803098962717740568294333243576282987977820082122708531285378700818406769 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP3 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625) (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625 : Int) * 1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 = (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625 : Int) * 1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP3 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 3 q11EdgeS005G004082P00LogP3 q11EdgeS005G004082P00LogP4 q11EdgeS005G004082P00LogP3_exact hBridge19
theorem q11EdgeS005G004082P00LogP5_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P00LogP5 := by
  have hBridge1 : q11EdgeS005G004082P00LogP5 = N3.frac (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625) (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449) := by simp only [q11EdgeS005G004082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP4 = N3.frac (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625) (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841) := by simp only [q11EdgeS005G004082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21741940811700968198260971287915508209160457369457199760002520728583943545347418487937890625 : Int) * (68284884204416662614225 : Int) * (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 : Int) = (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625 : Int) * 1342631440603330068979177111390561499733544335083205284465514746326042019619880037976054989757675841 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP4 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625) (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625 : Int) * 8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 = (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625 : Int) * 8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP4 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 4 q11EdgeS005G004082P00LogP4 q11EdgeS005G004082P00LogP5 q11EdgeS005G004082P00LogP4_exact hBridge19
theorem q11EdgeS005G004082P00LogP6_exact : (q11EdgeS005G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P00LogP6 := by
  have hBridge1 : q11EdgeS005G004082P00LogP6 = N3.frac (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625) (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361) := by simp only [q11EdgeS005G004082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P00LogP5 = N3.frac (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625) (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449) := by simp only [q11EdgeS005G004082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge10 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge9.trans hBridge8
  have hInt11 : (8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1484645910706281435589865482446330226993943784330411576205923422220714990767083231999131902295181485637244619140625 : Int) * (68284884204416662614225 : Int) * (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 : Int) = (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625 : Int) * 8127294856234526075263418988632443701024701544272940096024234677923172436225902350526301475304899980078922513001764973522449 * 6053258258709041814548689 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P00LogP5 * (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625) (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625 : Int) * 49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 = (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625 : Int) * 49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P00LogP5 * (q11EdgeS005G004082P00LogY ^ 2)) = q11EdgeS005G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00LogY ^ 2) 5 q11EdgeS005G004082P00LogP5 q11EdgeS005G004082P00LogP6 q11EdgeS005G004082P00LogP5_exact hBridge19
def q11EdgeS005G004082P00LogPositive : QI := ⟨((249141774831 : Rat) / 274877906944), ((996567099327 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P00LogPositive_exact : logPos q11EdgeS005G004082P00LogArgument q11EdgeS005G004082P00LogK = q11EdgeS005G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P00LogArgument q11EdgeS005G004082P00LogK q11EdgeS005G004082P00LogDown q11EdgeS005G004082P00LogUp q11EdgeS005G004082P00LogY q11EdgeS005G004082P00LogH0 q11EdgeS005G004082P00LogP6 q11EdgeS005G004082P00LogPositive
    q11EdgeS005G004082P00LogDown_exact q11EdgeS005G004082P00LogUp_exact q11EdgeS005G004082P00LogY_exact q11EdgeS005G004082P00LogH0_exact q11EdgeS005G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00LogDown = N3.frac (1360825393591) (1099511627776) := by simp only [q11EdgeS005G004082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P00LogUp = N3.frac (170103174199) (137438953472) := by simp only [q11EdgeS005G004082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P00LogY = N3.frac (261313765815) (2460337021367) := by simp only [q11EdgeS005G004082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P00LogH0 = N3.frac (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348) (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573) := by simp only [q11EdgeS005G004082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P00LogP6 = N3.frac (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625) (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361) := by simp only [q11EdgeS005G004082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1360825393591 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2460337021367 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2460337021367 ≤ (261313765815 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (261313765815 : Int) * (628170917296136399270998566855606214697549666401468038955430293404879085083924880290629032759283562647338480883926828453472348 : Int) * (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) = (164149707974116320043399056220506503307334104580364592903806608913359312218012205789317344205499388156805489226740309448086351768850183620 : Int) * 2460337021367 * 625801703930058507795283262124698164978902018909016387393866070200084277589394480990525213598477298466077033501135902961228573 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0) = N3.frac (164149707974116320043399056220506503307334104580364592903806608913359312218012205789317344205499388156805489226740309448086351768850183620) (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (164149707974116320043399056220506503307334104580364592903806608913359312218012205789317344205499388156805489226740309448086351768850183620 : Int) * (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) = (328299415948232640086798112441013006614668209160729185807613217826718624436024411578634688410998776313610978453480618896172703537700367240 : Int) * 1 * 1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) = N3.frac (328299415948232640086798112441013006614668209160729185807613217826718624436024411578634688410998776313610978453480618896172703537700367240) (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (121040252495625448975363217458316080992382237116450944244220364382695164590575529789376626136153157018444857716997479172287858961475280353191861902627943085686487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (261313765815 : Int) * (101378874097139148131042184043865713501858665122924638437304401423745086534649849194892449014271630045244845563066093750224447285400390625 : Int) * (121040252495625448975363217458316080992382237116450944244220364382695164590575529789376626136153157018444857716997479172287858961475280353191861902627943085686487 : Int) = (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 2460337021367 * 49196614709465159642041375383460888965200061047336702185829440754692346611486214994836345728851355659845761508717339541503649694398286630239545019361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) = N3.frac (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375) (121040252495625448975363217458316080992382237116450944244220364382695164590575529789376626136153157018444857716997479172287858961475280353191861902627943085686487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2460337021367 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (261313765815 : Int) * (261313765815 : Int) * (6053258258709041814548689 : Int) = (68284884204416662614225 : Int) * 2460337021367 * 2460337021367 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) = N3.frac (68284884204416662614225) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082P00LogY ^ 2) = (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogY) := pow_two q11EdgeS005G004082P00LogY
  have hBridge38 : (q11EdgeS005G004082P00LogY ^ 2) = N3.frac (68284884204416662614225) (6053258258709041814548689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6053258258709041814548689 - (68284884204416662614225 : Int) * 1) * (6053258258709041814548689 : Int) = (5984973374504625151934464 : Int) * 1 * 6053258258709041814548689 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2)) = N3.frac (5984973374504625151934464) (6053258258709041814548689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (121040252495625448975363217458316080992382237116450944244220364382695164590575529789376626136153157018444857716997479172287858961475280353191861902627943085686487 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6053258258709041814548689 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (119674835843552878301430980671000185084685150469226702202335724089724862520310869500158363112408524603659055548737441818544523361184968460078088834665124108173312 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5984973374504625151934464 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 6053258258709041814548689 * (119674835843552878301430980671000185084685150469226702202335724089724862520310869500158363112408524603659055548737441818544523361184968460078088834665124108173312 : Int) = (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 121040252495625448975363217458316080992382237116450944244220364382695164590575529789376626136153157018444857716997479172287858961475280353191861902627943085686487 * (5984973374504625151934464 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))) = N3.frac (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375) (119674835843552878301430980671000185084685150469226702202335724089724862520310869500158363112408524603659055548737441818544523361184968460078088834665124108173312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (119674835843552878301430980671000185084685150469226702202335724089724862520310869500158363112408524603659055548737441818544523361184968460078088834665124108173312 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * (59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 : Int) = (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 1 * 119674835843552878301430980671000185084685150469226702202335724089724862520310869500158363112408524603659055548737441818544523361184968460078088834665124108173312 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2)))) = N3.frac (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375) (59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G004082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G004082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((170103174199 : Int) * 1099511627776 - (1360825393591 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1360825393591 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1360825393591 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1360825393591 : Int) = (1 : Int) * 1099511627776 * (1360825393591 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) / q11EdgeS005G004082P00LogDown) = N3.frac (1) (1360825393591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((328299415948232640086798112441013006614668209160729185807613217826718624436024411578634688410998776313610978453480618896172703537700367240 : Int) * 59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 - (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291) * (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) = (982431631655755867421982790195703554359392380220207784213075474962358867097380040431488034460760401606980841700631972726610414249427910064437519883836655201982805 : Int) * 1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 * 59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) = N3.frac (982431631655755867421982790195703554359392380220207784213075474962358867097380040431488034460760401606980841700631972726610414249427910064437519883836655201982805) (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((982431631655755867421982790195703554359392380220207784213075474962358867097380040431488034460760401606980841700631972726610414249427910064437519883836655201982805 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) * (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Int) = (1991316900749051520936303732574611963710442699938656572005287914304458812378079280186917967892982804167209938912902315487282210334770197884587305445540262152138377894408177189977 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogK : Rat) * L2.lo)) = N3.frac (1991316900749051520936303732574611963710442699938656572005287914304458812378079280186917967892982804167209938912902315487282210334770197884587305445540262152138377894408177189977) (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((328299415948232640086798112441013006614668209160729185807613217826718624436024411578634688410998776313610978453480618896172703537700367240 : Int) * 59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 + (26491695364408188916183752213124854745332578785160437156499309913513276122972400575539191715827204326441429427802895035612986321624930144290771484375 : Int) * 1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291) * (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) = (982431631659835588508101651288795852200213607850989001345990182284459760824061084954425784149393437131218231166903952858492060084912309957967759126057434010576555 : Int) * 1539683100213673366767083971347910970948122547600752089540415415002601073236658808429377707773789080034797006697752178902691062181671919291 * 59837417921776439150715490335500092542342575234613351101167862044862431260155434750079181556204262301829527774368720909272261680592484230039044417332562054086656 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) = N3.frac (982431631659835588508101651288795852200213607850989001345990182284459760824061084954425784149393437131218231166903952858492060084912309957967759126057434010576555) (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1360825393591 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((982431631659835588508101651288795852200213607850989001345990182284459760824061084954425784149393437131218231166903952858492060084912309957967759126057434010576555 : Int) * 1360825393591 + (1 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) * (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) = (982431631663221387451651919562608761720200848123957599082717444231124591737438589909042590780056864398044404128056659257604015830243407188540192177683109022230187 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 * 1360825393591 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) / q11EdgeS005G004082P00LogDown)) = N3.frac (982431631663221387451651919562608761720200848123957599082717444231124591737438589909042590780056864398044404128056659257604015830243407188540192177683109022230187) (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((982431631663221387451651919562608761720200848123957599082717444231124591737438589909042590780056864398044404128056659257604015830243407188540192177683109022230187 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512) * (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Int) = (1991316900752611358293956687890622435614917702541988768238752321062686614976483437279493500580326607223364027604257264832029026597702922185981117836464751700802656125139477199783 : Int) * 4607481179976785814605092755833507125760378293065228034789925377454407207031968475756096979827728197240873638626391510013964149405621285713006420134607278164672512 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) / q11EdgeS005G004082P00LogDown)) + ((q11EdgeS005G004082P00LogK : Rat) * L2.hi)) = N3.frac (1991316900752611358293956687890622435614917702541988768238752321062686614976483437279493500580326607223364027604257264832029026597702922185981117836464751700802656125139477199783) (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (996567099324 : Int) * 2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 ≤ (1991316900749051520936303732574611963710442699938656572005287914304458812378079280186917967892982804167209938912902315487282210334770197884587305445540262152138377894408177189977 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1991316900749051520936303732574611963710442699938656572005287914304458812378079280186917967892982804167209938912902315487282210334770197884587305445540262152138377894408177189977 : Int) * 1099511627776 < ((996567099324 : Int)+1) * 2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogK : Rat) * L2.lo))) = N3.frac (996567099324) 1099511627776 := root129_rdn_cert (996567099324 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((996567099327 : Int)-1) * 2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 < (1991316900752611358293956687890622435614917702541988768238752321062686614976483437279493500580326607223364027604257264832029026597702922185981117836464751700802656125139477199783 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1991316900752611358293956687890622435614917702541988768238752321062686614976483437279493500580326607223364027604257264832029026597702922185981117836464751700802656125139477199783 : Int) * 1099511627776 ≤ (996567099327 : Int) * 2197018232334511668493791940609696925049008509190191285510027588584140399471267927053497781671394442196308917344280009276372980788050310951712808673194541056000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) / q11EdgeS005G004082P00LogDown)) + ((q11EdgeS005G004082P00LogK : Rat) * L2.hi))) = N3.frac (996567099327) 1099511627776 := root129_rup_cert (996567099327 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082P00LogPositive.lo = N3.frac (249141774831) (274877906944) := by simp only [q11EdgeS005G004082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082P00LogPositive.hi = N3.frac (996567099327) (1099511627776) := by simp only [q11EdgeS005G004082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (996567099324 : Int) * 274877906944 = (249141774831 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogK : Rat) * L2.lo))) = q11EdgeS005G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (996567099327 : Int) * 1099511627776 = (996567099327 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P00LogY * q11EdgeS005G004082P00LogP6) / ((1 : Rat) - (q11EdgeS005G004082P00LogY ^ 2))))) + ((q11EdgeS005G004082P00LogUp - q11EdgeS005G004082P00LogDown) / q11EdgeS005G004082P00LogDown)) + ((q11EdgeS005G004082P00LogK : Rat) * L2.hi))) = q11EdgeS005G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082P00LogValue : QI := ⟨((249141774831 : Rat) / 274877906944), ((996567099327 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P00LogValue_exact : logI q11EdgeS005G004082P00LogArgument = q11EdgeS005G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P00LogArgument q11EdgeS005G004082P00LogK q11EdgeS005G004082P00LogPositive q11EdgeS005G004082P00LogValue q11EdgeS005G004082P00LogK_exact q11EdgeS005G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00LogArgument = N3.frac (705191530854761421558713602275317052617281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (705191530854761421558713602275317052617281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P00LogPositive.lo = N3.frac (249141774831) (274877906944) := by simp only [q11EdgeS005G004082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P00LogPositive.hi = N3.frac (996567099327) (1099511627776) := by simp only [q11EdgeS005G004082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P00LogValue.lo = N3.frac (249141774831) (274877906944) := by simp only [q11EdgeS005G004082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P00LogValue.hi = N3.frac (996567099327) (1099511627776) := by simp only [q11EdgeS005G004082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (249141774831 : Int) * 274877906944 = (249141774831 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P00LogPositive.lo = q11EdgeS005G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (996567099327 : Int) * 1099511627776 = (996567099327 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P00LogPositive.hi = q11EdgeS005G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P00AtanMagnitude : Rat := ((585331060371960744159 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P00AtanReduced : Rat := ((585331060371960744159 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P00AtanRatio : Rat := ((534888046775342976636 : Rat) / 4164574774065882232477)
def q11EdgeS005G004082P00AtanDown : Rat := ((17652331237 : Rat) / 137438953472)
def q11EdgeS005G004082P00AtanUp : Rat := ((141218649897 : Rat) / 1099511627776)
def q11EdgeS005G004082P00AtanIndex : Nat := 3
theorem q11EdgeS005G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P00AtanArgument = q11EdgeS005G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P00AtanArgument = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (585331060371960744159 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P00AtanMagnitude = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (585331060371960744159 : Int) * 602145398237500000000 = (585331060371960744159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P00AtanArgument = q11EdgeS005G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P00AtanMagnitude = q11EdgeS005G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P00AtanMagnitude = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (585331060371960744159 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P00AtanReduced = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (585331060371960744159 : Int) * 602145398237500000000 = (585331060371960744159 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P00AtanMagnitude = q11EdgeS005G004082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P00AtanIndex_exact : atIdx q11EdgeS005G004082P00AtanReduced = q11EdgeS005G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P00AtanReduced = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 602145398237500000000 ≤ (585331060371960744159 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 602145398237500000000 ≤ (585331060371960744159 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 602145398237500000000 ≤ (585331060371960744159 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082P00AtanIndex]
theorem q11EdgeS005G004082P00AtanRatio_exact : (q11EdgeS005G004082P00AtanReduced - (q11EdgeS005G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P00AtanReduced * ((q11EdgeS005G004082P00AtanIndex : Rat) / 4)) = q11EdgeS005G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P00AtanReduced = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G004082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((585331060371960744159 : Int) * 4 - (3 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (133722011693835744159 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P00AtanReduced - ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (133722011693835744159) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (585331060371960744159 : Int) * (3 : Int) * (2408581592950000000000 : Int) = (1755993181115882232477 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P00AtanReduced * ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1755993181115882232477) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2408581592950000000000 + (1755993181115882232477 : Int) * 1) * (2408581592950000000000 : Int) = (4164574774065882232477 : Int) * 1 * 2408581592950000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P00AtanReduced * ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4164574774065882232477) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4164574774065882232477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4164574774065882232477 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (133722011693835744159 : Int) * 2408581592950000000000 * (4164574774065882232477 : Int) = (534888046775342976636 : Int) * 602145398237500000000 * (4164574774065882232477 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P00AtanReduced - ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P00AtanReduced * ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (534888046775342976636) (4164574774065882232477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P00AtanRatio = N3.frac (534888046775342976636) (4164574774065882232477) := by simp only [q11EdgeS005G004082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4164574774065882232477 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4164574774065882232477 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (534888046775342976636 : Int) * 4164574774065882232477 = (534888046775342976636 : Int) * 4164574774065882232477 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P00AtanReduced - ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P00AtanReduced * ((q11EdgeS005G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P00AtanDown_exact : rdn q11EdgeS005G004082P00AtanRatio = q11EdgeS005G004082P00AtanDown := by
  have hBridge1 : q11EdgeS005G004082P00AtanRatio = N3.frac (534888046775342976636) (4164574774065882232477) := by simp only [q11EdgeS005G004082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4164574774065882232477 : Nat) := by decide +kernel
  have hInt3 : (141218649896 : Int) * 4164574774065882232477 ≤ (534888046775342976636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (534888046775342976636 : Int) * 1099511627776 < ((141218649896 : Int)+1) * 4164574774065882232477 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P00AtanRatio) = N3.frac (141218649896) 1099511627776 := root129_rdn_cert (141218649896 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (141218649896 : Int) * 137438953472 = (17652331237 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P00AtanRatio) = q11EdgeS005G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P00AtanUp_exact : rup q11EdgeS005G004082P00AtanRatio = q11EdgeS005G004082P00AtanUp := by
  have hBridge1 : q11EdgeS005G004082P00AtanRatio = N3.frac (534888046775342976636) (4164574774065882232477) := by simp only [q11EdgeS005G004082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4164574774065882232477 : Nat) := by decide +kernel
  have hInt3 : ((141218649897 : Int)-1) * 4164574774065882232477 < (534888046775342976636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (534888046775342976636 : Int) * 1099511627776 ≤ (141218649897 : Int) * 4164574774065882232477 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P00AtanRatio) = N3.frac (141218649897) 1099511627776 := root129_rup_cert (141218649897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P00AtanUp = N3.frac (141218649897) (1099511627776) := by simp only [q11EdgeS005G004082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (141218649897 : Int) * 1099511627776 = (141218649897 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P00AtanRatio) = q11EdgeS005G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P00AtanH0 : Rat := ((8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G004082P00AtanH1 : Rat := ((145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G004082P00AtanH2 : Rat := ((4616471133853492315090623596733539184829576620338073496529658557316397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G004082P00AtanH3 : Rat := ((34877271827363725099318120013435292541481174095 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G004082P00AtanH4 : Rat := ((204979682063357495851103 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P00AtanP1 : Rat := ((311604798100765950169 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G004082P00AtanP2 : Rat := ((97097550199419111105532398437461391128561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G004082P00AtanP3 : Rat := ((30256062525968978738305621859967024576578530436999996398676809 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G004082P00AtanP4 : Rat := ((9427934254728714262817956541923333763679782802424946126340405966691828793229930721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G004082P00AtanP5 : Rat := ((2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G004082P00AtanP6 : Rat := ((915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G004082P00AtanH6_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 6 0 = q11EdgeS005G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P00AtanH5_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 5 1 = q11EdgeS005G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-311604798100765950169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH6)) = q11EdgeS005G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 5 0 q11EdgeS005G004082P00AtanH6 q11EdgeS005G004082P00AtanH5 q11EdgeS005G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_060d63ba936d775f : q11EdgeS005G004082P00AtanH4 = N3.frac (204979682063357495851103) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanH4_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 4 2 = q11EdgeS005G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH4 = N3.frac (204979682063357495851103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_060d63ba936d775f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-311604798100765950169 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-311604798100765950169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH5) = N3.frac (-311604798100765950169) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-311604798100765950169 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (204979682063357495851103 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH5)) = N3.frac (204979682063357495851103) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (204979682063357495851103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (204979682063357495851103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH5)) = q11EdgeS005G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 4 1 q11EdgeS005G004082P00AtanH5 q11EdgeS005G004082P00AtanH4 q11EdgeS005G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6fc0cd46ade0ec43 : q11EdgeS005G004082P00AtanH3 = N3.frac (34877271827363725099318120013435292541481174095) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanH3_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 3 3 = q11EdgeS005G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH3 = N3.frac (34877271827363725099318120013435292541481174095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6fc0cd46ade0ec43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH4 = N3.frac (204979682063357495851103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_060d63ba936d775f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-311604798100765950169 : Int) * (204979682063357495851103 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-63872652444111708124922532919958869141686407 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH4) = N3.frac (-63872652444111708124922532919958869141686407) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-63872652444111708124922532919958869141686407 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (34877271827363725099318120013435292541481174095 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH4)) = N3.frac (34877271827363725099318120013435292541481174095) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (34877271827363725099318120013435292541481174095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (34877271827363725099318120013435292541481174095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH4)) = q11EdgeS005G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 3 2 q11EdgeS005G004082P00AtanH4 q11EdgeS005G004082P00AtanH3 q11EdgeS005G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aceaf7cdaa490143 : q11EdgeS005G004082P00AtanH2 = N3.frac (4616471133853492315090623596733539184829576620338073496529658557316397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanH2_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 2 4 = q11EdgeS005G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH2 = N3.frac (4616471133853492315090623596733539184829576620338073496529658557316397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aceaf7cdaa490143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH3 = N3.frac (34877271827363725099318120013435292541481174095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6fc0cd46ade0ec43
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-311604798100765950169 : Int) * (34877271827363725099318120013435292541481174095 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-10867925246071205867087353418522365875611730173416137164308383672055 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH3) = N3.frac (-10867925246071205867087353418522365875611730173416137164308383672055) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-10867925246071205867087353418522365875611730173416137164308383672055 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4616471133853492315090623596733539184829576620338073496529658557316397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH3)) = N3.frac (4616471133853492315090623596733539184829576620338073496529658557316397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4616471133853492315090623596733539184829576620338073496529658557316397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4616471133853492315090623596733539184829576620338073496529658557316397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH3)) = q11EdgeS005G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 2 3 q11EdgeS005G004082P00AtanH3 q11EdgeS005G004082P00AtanH2 q11EdgeS005G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3635ad8db682959a : q11EdgeS005G004082P00AtanH1 = N3.frac (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanH1_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 1 5 = q11EdgeS005G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH1 = N3.frac (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3635ad8db682959a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH2 = N3.frac (4616471133853492315090623596733539184829576620338073496529658557316397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_aceaf7cdaa490143
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-311604798100765950169 : Int) * (4616471133853492315090623596733539184829576620338073496529658557316397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1438514555602431534668874053123234161581492247875514082077631701646314477889934490468621093 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH2) = N3.frac (-1438514555602431534668874053123234161581492247875514082077631701646314477889934490468621093) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1438514555602431534668874053123234161581492247875514082077631701646314477889934490468621093 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH2)) = N3.frac (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH2)) = q11EdgeS005G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 1 4 q11EdgeS005G004082P00AtanH2 q11EdgeS005G004082P00AtanH1 q11EdgeS005G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c18f02a71814db8 : q11EdgeS005G004082P00AtanH0 = N3.frac (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanH0_exact : hsum (-q11EdgeS005G004082P00AtanDown ^ 2) 0 6 = q11EdgeS005G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge8 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (-311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P00AtanH0 = N3.frac (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c18f02a71814db8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P00AtanH1 = N3.frac (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3635ad8db682959a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-311604798100765950169 : Int) * (145610019986043282817834549078928751839321382419884259010718756986123085598775933987145376987 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-45372780879199511979728936975059769850257787281771211228112947983693548394480583425272547084213108170030761360803 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH1) = N3.frac (-45372780879199511979728936975059769850257787281771211228112947983693548394480583425272547084213108170030761360803) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-45372780879199511979728936975059769850257787281771211228112947983693548394480583425272547084213108170030761360803 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH1)) = N3.frac (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P00AtanDown ^ 2)) * q11EdgeS005G004082P00AtanH1)) = q11EdgeS005G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P00AtanDown ^ 2) 0 5 q11EdgeS005G004082P00AtanH1 q11EdgeS005G004082P00AtanH0 q11EdgeS005G004082P00AtanH1_exact hBridge33
theorem q11EdgeS005G004082P00AtanP0_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3cd446220a27e6b : q11EdgeS005G004082P00AtanP1 = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP1_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP1 = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3cd446220a27e6b
  have hBridge2 : q11EdgeS005G004082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP0 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311604798100765950169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (311604798100765950169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP0 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 0 q11EdgeS005G004082P00AtanP0 q11EdgeS005G004082P00AtanP1 q11EdgeS005G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a181832127f2c1d8 : q11EdgeS005G004082P00AtanP2 = N3.frac (97097550199419111105532398437461391128561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP2_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP2 = N3.frac (97097550199419111105532398437461391128561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a181832127f2c1d8
  have hBridge2 : q11EdgeS005G004082P00AtanP1 = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a3cd446220a27e6b
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311604798100765950169 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (97097550199419111105532398437461391128561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP1 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (97097550199419111105532398437461391128561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97097550199419111105532398437461391128561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (97097550199419111105532398437461391128561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP1 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 1 q11EdgeS005G004082P00AtanP1 q11EdgeS005G004082P00AtanP2 q11EdgeS005G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1bbd84d73be28af9 : q11EdgeS005G004082P00AtanP3 = N3.frac (30256062525968978738305621859967024576578530436999996398676809) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP3_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP3 = N3.frac (30256062525968978738305621859967024576578530436999996398676809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1bbd84d73be28af9
  have hBridge2 : q11EdgeS005G004082P00AtanP2 = N3.frac (97097550199419111105532398437461391128561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a181832127f2c1d8
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97097550199419111105532398437461391128561 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (30256062525968978738305621859967024576578530436999996398676809 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP2 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (30256062525968978738305621859967024576578530436999996398676809) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30256062525968978738305621859967024576578530436999996398676809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (30256062525968978738305621859967024576578530436999996398676809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP2 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 2 q11EdgeS005G004082P00AtanP2 q11EdgeS005G004082P00AtanP3 q11EdgeS005G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b849550752fdf142 : q11EdgeS005G004082P00AtanP4 = N3.frac (9427934254728714262817956541923333763679782802424946126340405966691828793229930721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP4_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP4 = N3.frac (9427934254728714262817956541923333763679782802424946126340405966691828793229930721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b849550752fdf142
  have hBridge2 : q11EdgeS005G004082P00AtanP3 = N3.frac (30256062525968978738305621859967024576578530436999996398676809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1bbd84d73be28af9
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30256062525968978738305621859967024576578530436999996398676809 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (9427934254728714262817956541923333763679782802424946126340405966691828793229930721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP3 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (9427934254728714262817956541923333763679782802424946126340405966691828793229930721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9427934254728714262817956541923333763679782802424946126340405966691828793229930721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (9427934254728714262817956541923333763679782802424946126340405966691828793229930721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP3 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 3 q11EdgeS005G004082P00AtanP3 q11EdgeS005G004082P00AtanP4 q11EdgeS005G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58103f3226174c4e : q11EdgeS005G004082P00AtanP5 = N3.frac (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP5_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP5 = N3.frac (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_58103f3226174c4e
  have hBridge2 : q11EdgeS005G004082P00AtanP4 = N3.frac (9427934254728714262817956541923333763679782802424946126340405966691828793229930721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b849550752fdf142
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9427934254728714262817956541923333763679782802424946126340405966691828793229930721 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP4 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP4 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 4 q11EdgeS005G004082P00AtanP4 q11EdgeS005G004082P00AtanP5 q11EdgeS005G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d777ce13e6e89bcf : q11EdgeS005G004082P00AtanP6 = N3.frac (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanP6_exact : (q11EdgeS005G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P00AtanP6 = N3.frac (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d777ce13e6e89bcf
  have hBridge2 : q11EdgeS005G004082P00AtanP5 = N3.frac (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_58103f3226174c4e
  have hBridge3 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17652331237 : Int) * (17652331237 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (311604798100765950169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P00AtanDown ^ 2) = (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanDown) := pow_two q11EdgeS005G004082P00AtanDown
  have hBridge10 : (q11EdgeS005G004082P00AtanDown ^ 2) = N3.frac (311604798100765950169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2937789549952036305973710033039352727339872666282811463801079974218328965335895423829285961591608241849 : Int) * (311604798100765950169 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P00AtanP5 * (q11EdgeS005G004082P00AtanDown ^ 2)) = N3.frac (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P00AtanP5 * (q11EdgeS005G004082P00AtanDown ^ 2)) = q11EdgeS005G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P00AtanDown ^ 2) 5 q11EdgeS005G004082P00AtanP5 q11EdgeS005G004082P00AtanP6 q11EdgeS005G004082P00AtanP5_exact hBridge19
def q11EdgeS005G004082P00AtanSeries : QI := ⟨((35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323 : Rat) / (45045 * 2 ^ 481)), ((35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G004082P00AtanShifted : QI := ⟨((20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082P00AtanPositive : QI := ⟨((20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G004082P00AtanValue : QI := ⟨((26499583539 : Rat) / 34359738368), ((423993336625 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_63074dcafcb929cd : q11EdgeS005G004082P00AtanSeries.lo = N3.frac (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00e02c2718a16f8c : q11EdgeS005G004082P00AtanSeries.hi = N3.frac (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanSeries_exact : atser q11EdgeS005G004082P00AtanRatio = q11EdgeS005G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P00AtanRatio q11EdgeS005G004082P00AtanDown q11EdgeS005G004082P00AtanUp q11EdgeS005G004082P00AtanH0 q11EdgeS005G004082P00AtanP6 q11EdgeS005G004082P00AtanSeries
    q11EdgeS005G004082P00AtanDown_exact q11EdgeS005G004082P00AtanUp_exact q11EdgeS005G004082P00AtanH0_exact q11EdgeS005G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00AtanDown = N3.frac (17652331237) (137438953472) := by simp only [q11EdgeS005G004082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P00AtanUp = N3.frac (141218649897) (1099511627776) := by simp only [q11EdgeS005G004082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P00AtanH0 = N3.frac (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4c18f02a71814db8
  have hBridge7 : q11EdgeS005G004082P00AtanP6 = N3.frac (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_d777ce13e6e89bcf
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (17652331237 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17652331237 : Int) * (8287632069615604593888610537328994297203044005452773021220668585568029226156168511334885691024687813179759643083357 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (146296026463238495555340619086619960578312155428939583530764471943047129697405470852872591251499427222766291443752313765922609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) = N3.frac (146296026463238495555340619086619960578312155428939583530764471943047129697405470852872591251499427222766291443752313765922609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17652331237 : Int) * (915429319575344338209079934903626534866788860061920730067278783970749177151508636938935205170565809065084035528726034422481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) = N3.frac (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat)) = N3.frac (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((146296026463238495555340619086619960578312155428939583530764471943047129697405470852872591251499427222766291443752313765922609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) - ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat))) = N3.frac (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((146296026463238495555340619086619960578312155428939583530764471943047129697405470852872591251499427222766291443752313765922609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (16159461573205506436399234371929213266011086628354665057584470389874230594123622593512457983751382744323760686393748388251098611338997 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (35924899501300414554866708947409630707214165689844456010592475132157654850270405408047558868963527657288489339260224150942745368631180943661237973533 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) + ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat))) = N3.frac (35924899501300414554866708947409630707214165689844456010592475132157654850270405408047558868963527657288489339260224150942745368631180943661237973533) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((141218649897 : Int) * 137438953472 - (17652331237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P00AtanUp - q11EdgeS005G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((35924899501300414554866708947409630707214165689844456010592475132157654850270405408047558868963527657288489339260224150942745368631180943661237973533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) + ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P00AtanUp - q11EdgeS005G004082P00AtanDown)) = N3.frac (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P00AtanSeries.lo = N3.frac (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63074dcafcb929cd
  have hBridge52 : q11EdgeS005G004082P00AtanSeries.hi = N3.frac (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00e02c2718a16f8c
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) - ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat))) = q11EdgeS005G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanH0) + ((q11EdgeS005G004082P00AtanDown * q11EdgeS005G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P00AtanUp - q11EdgeS005G004082P00AtanDown)) = q11EdgeS005G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f88f6325b6bc882 : q11EdgeS005G004082P00AtanShifted.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c20697f2e0bfaa24 : q11EdgeS005G004082P00AtanShifted.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanShifted_exact : atanS q11EdgeS005G004082P00AtanReduced = q11EdgeS005G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P00AtanReduced q11EdgeS005G004082P00AtanRatio q11EdgeS005G004082P00AtanIndex q11EdgeS005G004082P00AtanSeries q11EdgeS005G004082P00AtanShifted
    q11EdgeS005G004082P00AtanIndex_exact q11EdgeS005G004082P00AtanRatio_exact q11EdgeS005G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P00AtanSeries.lo = N3.frac (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_63074dcafcb929cd
  have hBridge9 : q11EdgeS005G004082P00AtanSeries.hi = N3.frac (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00e02c2718a16f8c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (35924899501188429486164394787805384013016696241910999180257977303308594470468576990030282164390486323461092256842060489386036692300600830284658724323 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G004082P00AtanSeries.lo) = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (35924899501556199323115893419165836105076002910547266753499977022980933959817998351274652692840311062596313400281197180518950524764118960304682873373 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G004082P00AtanSeries.hi) = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P00AtanShifted.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f88f6325b6bc882
  have hBridge21 : q11EdgeS005G004082P00AtanShifted.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c20697f2e0bfaa24
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G004082P00AtanSeries.lo) = q11EdgeS005G004082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G004082P00AtanSeries.hi) = q11EdgeS005G004082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_425cb946e871c972 : q11EdgeS005G004082P00AtanPositive.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_272c87dca0e9ca53 : q11EdgeS005G004082P00AtanPositive.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P00AtanPositive_exact : atanP q11EdgeS005G004082P00AtanMagnitude = q11EdgeS005G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P00AtanMagnitude q11EdgeS005G004082P00AtanReduced q11EdgeS005G004082P00AtanShifted q11EdgeS005G004082P00AtanPositive
    q11EdgeS005G004082P00AtanReduced_exact q11EdgeS005G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00AtanMagnitude = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (585331060371960744159 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P00AtanShifted.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f88f6325b6bc882
  have hBridge10 : q11EdgeS005G004082P00AtanShifted.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c20697f2e0bfaa24
  have hBridge11 : q11EdgeS005G004082P00AtanPositive.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_425cb946e871c972
  have hBridge12 : q11EdgeS005G004082P00AtanPositive.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_272c87dca0e9ca53
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P00AtanShifted.lo = q11EdgeS005G004082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P00AtanShifted.hi = q11EdgeS005G004082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P00AtanValue_exact : atanI q11EdgeS005G004082P00AtanArgument = q11EdgeS005G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P00AtanArgument q11EdgeS005G004082P00AtanMagnitude q11EdgeS005G004082P00AtanPositive q11EdgeS005G004082P00AtanValue
    q11EdgeS005G004082P00AtanMagnitude_exact q11EdgeS005G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00AtanArgument = N3.frac (585331060371960744159) (602145398237500000000) := by simp only [q11EdgeS005G004082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (585331060371960744159 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P00AtanPositive.lo = N3.frac (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_425cb946e871c972
  have hBridge10 : q11EdgeS005G004082P00AtanPositive.hi = N3.frac (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_272c87dca0e9ca53
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (847986673248 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6527302745304843233083047458949668369387644252539025642407476425989730703537049403367783675356489844840528403844405346805887118078055860189695970298711803028307968 rfl
  have hInt13 : (20685393781204113664955223444582021244552548205566019857308073439602215590632908274835450396988088602637840937855591751103911081952870595002806607085032854202198643 : Int) * 1099511627776 < ((847986673248 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20293674169860842432540435667887714184179403502958644624783595131307951100192263943174419925049202416072253142245484432919274255913632069273088029701288196971692031 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P00AtanPositive.lo) = N3.frac (847986673248) 1099511627776 := root129_rdn_cert (847986673248 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((847986673250 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18269788314754596441737647727379066731734727947341393373532680795552906163803512552615635706239542415975436913665479183312513094196090406374073476316148508080996351 rfl
  have hInt17 : (20685393781239186929767000269367103091951732886797359686345443256033740510174298008315619718849364983544123317031171459471707278002393533986406752155962103166817677 : Int) * 1099511627776 ≤ (847986673250 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8551188600411089223885835399458315821832319808156276893658390761744775639925800793926567894166149844937344632424410596412648279795597523088710523683851491919003648 rfl
  have hBridge18 : (rup q11EdgeS005G004082P00AtanPositive.hi) = N3.frac (847986673250) 1099511627776 := root129_rup_cert (847986673250 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P00AtanValue.lo = N3.frac (26499583539) (34359738368) := by simp only [q11EdgeS005G004082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P00AtanValue.hi = N3.frac (423993336625) (549755813888) := by simp only [q11EdgeS005G004082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (847986673248 : Int) * 34359738368 = (26499583539 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P00AtanPositive.lo) = q11EdgeS005G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (847986673250 : Int) * 549755813888 = (423993336625 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P00AtanPositive.hi) = q11EdgeS005G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P00 : EV := ⟨⟨((297319035425 : Rat) / 1099511627776), ((148659517715 : Rat) / 549755813888)⟩, ⟨((249141774831 : Rat) / 549755813888), ((996567099327 : Rat) / 2199023255552)⟩, ⟨((26499583539 : Rat) / 34359738368), ((423993336625 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G004082P00AtU_exact : edge q11EdgeS005G004082P00U q11EdgeS005G004082Y = q11EdgeS005G004082P00 := by
  refine q11Edge082_exact q11EdgeS005G004082P00U q11EdgeS005G004082Y q11EdgeS005G004082P00LogArgument q11EdgeS005G004082P00AtanArgument q11EdgeS005G004082P00LogValue q11EdgeS005G004082P00AtanValue q11EdgeS005G004082P00
    q11EdgeS005G004082P00LogArgument_exact q11EdgeS005G004082P00AtanArgument_exact q11EdgeS005G004082P00LogValue_exact q11EdgeS005G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P00U = N3.frac (585331060371960744159) (533749224457869205000) := by simp only [q11EdgeS005G004082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (585331060371960744159 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P00LogValue.lo = N3.frac (249141774831) (274877906944) := by simp only [q11EdgeS005G004082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P00LogValue.hi = N3.frac (996567099327) (1099511627776) := by simp only [q11EdgeS005G004082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (249141774831 : Int) * (549755813888 : Int) = (249141774831 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) = N3.frac (249141774831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (996567099327 : Int) * (2199023255552 : Int) = (996567099327 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) = N3.frac (996567099327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P00AtanValue.lo = N3.frac (26499583539) (34359738368) := by simp only [q11EdgeS005G004082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P00AtanValue.hi = N3.frac (423993336625) (549755813888) := by simp only [q11EdgeS005G004082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((249141774831 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-300614039057 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-300614039057) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (585331060371960744159 : Int) * (-300614039057 : Int) * (293431739303924680361026519040000 : Int) = (-175958734243931832092284410618063 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-175958734243931832092284410618063) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (114621773165595578266025984 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (26499583539 : Int) * (114621773165595578266025984 : Int) = (99728764270119091328203125 : Int) * 106749844891573841 * 34359738368 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.lo) = N3.frac (99728764270119091328203125) (114621773165595578266025984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (114621773165595578266025984 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (293431739303924680361026519040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-175958734243931832092284410618063 : Int) * 114621773165595578266025984 + (99728764270119091328203125 : Int) * 293431739303924680361026519040000) * (293431739303924680361026519040000 : Int) = (79346902287573041707915589381937 : Int) * 293431739303924680361026519040000 * 114621773165595578266025984 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.lo)) = N3.frac (79346902287573041707915589381937) (293431739303924680361026519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((996567099327 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1202456156225 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1202456156225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (46949078288627948857764243046400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (585331060371960744159 : Int) * (-1202456156225 : Int) * (46949078288627948857764243046400 : Int) = (-28153397478958853407520870409591 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-28153397478958853407520870409591) (46949078288627948857764243046400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (423993336625 : Int) * (1833948370649529252256415744 : Int) = (1595660228325668869990234375 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.hi) = N3.frac (1595660228325668869990234375) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46949078288627948857764243046400 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (46949078288627948857764243046400 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-28153397478958853407520870409591 : Int) * 1833948370649529252256415744 + (1595660228325668869990234375 : Int) * 46949078288627948857764243046400) * (46949078288627948857764243046400 : Int) = (12695504366178269664229129590409 : Int) * 46949078288627948857764243046400 * 1833948370649529252256415744 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.hi)) = N3.frac (12695504366178269664229129590409) (46949078288627948857764243046400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (293431739303924680361026519040000 : Nat) := by decide +kernel
  have hInt79 : (297319035425 : Int) * 293431739303924680361026519040000 ≤ (79346902287573041707915589381937 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (79346902287573041707915589381937 : Int) * 1099511627776 < ((297319035425 : Int)+1) * 293431739303924680361026519040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.lo))) = N3.frac (297319035425) 1099511627776 := root129_rdn_cert (297319035425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46949078288627948857764243046400 : Nat) := by decide +kernel
  have hInt83 : ((297319035430 : Int)-1) * 46949078288627948857764243046400 < (12695504366178269664229129590409 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (12695504366178269664229129590409 : Int) * 1099511627776 ≤ (297319035430 : Int) * 46949078288627948857764243046400 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.hi))) = N3.frac (297319035430) 1099511627776 := root129_rup_cert (297319035430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P00.g.lo = N3.frac (297319035425) (1099511627776) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (297319035425 : Int) * 1099511627776 = (297319035425 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.lo))) = q11EdgeS005G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P00.g.hi = N3.frac (148659517715) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (297319035430 : Int) * 549755813888 = (148659517715 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P00AtanValue.hi))) = q11EdgeS005G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P00.l.lo = N3.frac (249141774831) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (249141774831 : Int) * 549755813888 = (249141774831 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.lo) = q11EdgeS005G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P00.l.hi = N3.frac (996567099327) (2199023255552) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (996567099327 : Int) * 2199023255552 = (996567099327 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P00LogValue.hi) = q11EdgeS005G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P00.a.lo = N3.frac (26499583539) (34359738368) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (26499583539 : Int) * 34359738368 = (26499583539 : Int) * 34359738368 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P00AtanValue.lo = q11EdgeS005G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P00.a.hi = N3.frac (423993336625) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (423993336625 : Int) * 549755813888 = (423993336625 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P00AtanValue.hi = q11EdgeS005G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P00_exact : edge (q11EdgeS005G004082X - pinnedEdge 0) q11EdgeS005G004082Y = q11EdgeS005G004082P00 := by
  rw [q11EdgeS005G004082P00U_exact]
  exact q11EdgeS005G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
