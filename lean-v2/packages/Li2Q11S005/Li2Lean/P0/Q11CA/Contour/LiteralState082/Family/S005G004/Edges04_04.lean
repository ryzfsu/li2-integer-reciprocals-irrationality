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

def q11EdgeS005G004082P04U : Rat := ((318456448143026141659 : Rat) / 533749224457869205000)
def q11EdgeS005G004082P04LogArgument : Rat := ((463993589982469366214602661661860335272281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082P04AtanArgument : Rat := ((318456448143026141659 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082P04U_exact : q11EdgeS005G004082X - pinnedEdge 4 = q11EdgeS005G004082P04U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (24 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (318456448143026141659 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 4) = N3.frac (318456448143026141659) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P04U = N3.frac (318456448143026141659) (533749224457869205000) := by simp only [q11EdgeS005G004082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (318456448143026141659 : Int) * 533749224457869205000 = (318456448143026141659 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 4) = q11EdgeS005G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P04LogArgument_exact : q11EdgeS005G004082P04U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P04LogArgument := by
  have hBridge1 : q11EdgeS005G004082P04U = N3.frac (318456448143026141659) (533749224457869205000) := by simp only [q11EdgeS005G004082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (318456448143026141659 : Int) * (318456448143026141659 : Int) * (284888234609376841934138048887332025000000 : Int) = (101414509363871898108196411661860335272281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04U * q11EdgeS005G004082P04U) = N3.frac (101414509363871898108196411661860335272281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04U ^ 2) = (q11EdgeS005G004082P04U * q11EdgeS005G004082P04U) := pow_two q11EdgeS005G004082P04U
  have hBridge8 : (q11EdgeS005G004082P04U ^ 2) = N3.frac (101414509363871898108196411661860335272281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((101414509363871898108196411661860335272281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P04U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P04LogArgument = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 = (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P04U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P04AtanArgument_exact : q11EdgeS005G004082P04U / q11EdgeS005G004082Y = q11EdgeS005G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P04U = N3.frac (318456448143026141659) (533749224457869205000) := by simp only [q11EdgeS005G004082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (318456448143026141659 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (318456448143026141659 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04U / q11EdgeS005G004082Y) = N3.frac (318456448143026141659) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P04AtanArgument = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (318456448143026141659 : Int) * 602145398237500000000 = (318456448143026141659 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P04U / q11EdgeS005G004082Y) = q11EdgeS005G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P04LogK : Int := 1
def q11EdgeS005G004082P04LogDown : Rat := ((13990309549 : Rat) / 17179869184)
def q11EdgeS005G004082P04LogUp : Rat := ((895379811137 : Rat) / 1099511627776)
def q11EdgeS005G004082P04LogY : Rat := ((-3189559635 : Rat) / 31170178733)
theorem q11EdgeS005G004082P04LogK_exact : logRed q11EdgeS005G004082P04LogArgument = q11EdgeS005G004082P04LogK := by
  have hBridge1 : q11EdgeS005G004082P04LogArgument = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (136994964525116089035266075226305314534121 : Int) * 463993589982469366214602661661860335272281 + (-223121834029707145354144733863338666696048 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P04LogArgument.num = (463993589982469366214602661661860335272281 : Int) ∧ q11EdgeS005G004082P04LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (136994964525116089035266075226305314534121) (-223121834029707145354144733863338666696048) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 463993589982469366214602661661860335272281 := by decide +kernel
  have hInt6 : (463993589982469366214602661661860335272281 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 463993589982469366214602661661860335272281 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (463993589982469366214602661661860335272281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P04LogArgument / pow2z (1 : Int)) = N3.frac (463993589982469366214602661661860335272281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (463993589982469366214602661661860335272281 : Int) * 3 ≤ (4 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 569776469218753683868276097774664050000000 ≤ (463993589982469366214602661661860335272281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 463993589982469366214602661661860335272281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P04LogDown_exact : rdn (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK) = q11EdgeS005G004082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogArgument = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (463993589982469366214602661661860335272281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK) = N3.frac (463993589982469366214602661661860335272281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : (895379811136 : Int) * 569776469218753683868276097774664050000000 ≤ (463993589982469366214602661661860335272281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (463993589982469366214602661661860335272281 : Int) * 1099511627776 < ((895379811136 : Int)+1) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK)) = N3.frac (895379811136) 1099511627776 := root129_rdn_cert (895379811136 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P04LogDown = N3.frac (13990309549) (17179869184) := by simp only [q11EdgeS005G004082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (895379811136 : Int) * 17179869184 = (13990309549 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK)) = q11EdgeS005G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P04LogUp_exact : rup (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK) = q11EdgeS005G004082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogArgument = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (463993589982469366214602661661860335272281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (463993589982469366214602661661860335272281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK) = N3.frac (463993589982469366214602661661860335272281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : ((895379811137 : Int)-1) * 569776469218753683868276097774664050000000 < (463993589982469366214602661661860335272281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (463993589982469366214602661661860335272281 : Int) * 1099511627776 ≤ (895379811137 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK)) = N3.frac (895379811137) 1099511627776 := root129_rup_cert (895379811137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P04LogUp = N3.frac (895379811137) (1099511627776) := by simp only [q11EdgeS005G004082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (895379811137 : Int) * 1099511627776 = (895379811137 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P04LogArgument / pow2z q11EdgeS005G004082P04LogK)) = q11EdgeS005G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P04LogY_exact : logCoordinate q11EdgeS005G004082P04LogDown = q11EdgeS005G004082P04LogY := by
  have hBridge1 : q11EdgeS005G004082P04LogDown = N3.frac (13990309549) (17179869184) := by simp only [q11EdgeS005G004082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((13990309549 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3189559635 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P04LogDown - (1 : Rat)) = N3.frac (-3189559635) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((13990309549 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (31170178733 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P04LogDown + (1 : Rat)) = N3.frac (31170178733) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-3189559635 : Int) * 17179869184 * (31170178733 : Int) = (-3189559635 : Int) * 17179869184 * (31170178733 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P04LogDown - (1 : Rat)) / (q11EdgeS005G004082P04LogDown + (1 : Rat))) = N3.frac (-3189559635) (31170178733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P04LogDown = ((q11EdgeS005G004082P04LogDown - (1 : Rat)) / (q11EdgeS005G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P04LogDown = N3.frac (-3189559635) (31170178733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-3189559635 : Int) * 31170178733 = (-3189559635 : Int) * 31170178733 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P04LogDown = q11EdgeS005G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P04LogH0 : Rat := ((66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348 : Rat) / 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573)
def q11EdgeS005G004082P04LogH1 : Rat := ((69047099768390800836518681482685818518683044614397008083015331209560050929280127268237 : Rat) / 205838363538426885000437493106024736481844302619683266307603640871596081986857161628871)
def q11EdgeS005G004082P04LogH2 : Rat := ((71152317137864983578520181058550364336291622159182890807916302688 : Rat) / 353098997831655325261002539183890585673804543232539057099119139065)
def q11EdgeS005G004082P04LogH3 : Rat := ((10468934567148394969591062111096780856395431 : Rat) / 72685518943961297929721688167349309406841117)
def q11EdgeS005G004082P04LogH4 : Rat := ((10778940080705812337204 : Rat) / 96186424182469383043611)
def q11EdgeS005G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P04LogP1 : Rat := ((10173290665221333225 : Rat) / 971580042247165485289)
def q11EdgeS005G004082P04LogP2 : Rat := ((103495842959079516688542677646488900625 : Rat) / 943967778493003869217164781394146875413521)
def q11EdgeS005G004082P04LogP3 : Rat := ((1052893293064816692816489547415246174148057963927035765625 : Rat) / 917140254108195650028578023854261261490401410993607940517192569)
def q11EdgeS005G004082P04LogP4 : Rat := ((10711389509810449169101071683444506746845609262190920992196844881321125390625 : Rat) / 891075166833016818183712091368072452302356288396897256742872904206043644964749617441)
def q11EdgeS005G004082P04LogP5 : Rat := ((108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625 : Rat) / 865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449)
def q11EdgeS005G004082P04LogP6 : Rat := ((1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625 : Rat) / 841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761)
theorem q11EdgeS005G004082P04LogH6_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 6 0 = q11EdgeS005G004082P04LogH6 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P04LogH5_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 5 1 = q11EdgeS005G004082P04LogH5 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971580042247165485289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH6)) = q11EdgeS005G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 5 0 q11EdgeS005G004082P04LogH6 q11EdgeS005G004082P04LogH5 q11EdgeS005G004082P04LogH6_exact hBridge32
theorem q11EdgeS005G004082P04LogH4_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 4 2 = q11EdgeS005G004082P04LogH4 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH4 = N3.frac (10778940080705812337204) (96186424182469383043611) := by simp only [q11EdgeS005G004082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10687380464718820338179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (1 : Int) * (10687380464718820338179 : Int) = (10173290665221333225 : Int) * 971580042247165485289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH5) = N3.frac (10173290665221333225) (10687380464718820338179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10687380464718820338179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96186424182469383043611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10687380464718820338179 + (10173290665221333225 : Int) * 9) * (96186424182469383043611 : Int) = (10778940080705812337204 : Int) * 9 * 10687380464718820338179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH5)) = N3.frac (10778940080705812337204) (96186424182469383043611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96186424182469383043611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96186424182469383043611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10778940080705812337204 : Int) * 96186424182469383043611 = (10778940080705812337204 : Int) * 96186424182469383043611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH5)) = q11EdgeS005G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 4 1 q11EdgeS005G004082P04LogH5 q11EdgeS005G004082P04LogH4 q11EdgeS005G004082P04LogH5_exact hBridge32
theorem q11EdgeS005G004082P04LogH3_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 3 3 = q11EdgeS005G004082P04LogH3 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH3 = N3.frac (10468934567148394969591062111096780856395431) (72685518943961297929721688167349309406841117) := by simp only [q11EdgeS005G004082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH4 = N3.frac (10778940080705812337204) (96186424182469383043611) := by simp only [q11EdgeS005G004082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (96186424182469383043611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10383645563423042561388812595335615629548731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (10778940080705812337204 : Int) * (10383645563423042561388812595335615629548731 : Int) = (12184143389336058314607073680166460978100 : Int) * 971580042247165485289 * 96186424182469383043611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH4) = N3.frac (12184143389336058314607073680166460978100) (10383645563423042561388812595335615629548731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10383645563423042561388812595335615629548731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (72685518943961297929721688167349309406841117 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10383645563423042561388812595335615629548731 + (12184143389336058314607073680166460978100 : Int) * 7) * (72685518943961297929721688167349309406841117 : Int) = (10468934567148394969591062111096780856395431 : Int) * 7 * 10383645563423042561388812595335615629548731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH4)) = N3.frac (10468934567148394969591062111096780856395431) (72685518943961297929721688167349309406841117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72685518943961297929721688167349309406841117 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72685518943961297929721688167349309406841117 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10468934567148394969591062111096780856395431 : Int) * 72685518943961297929721688167349309406841117 = (10468934567148394969591062111096780856395431 : Int) * 72685518943961297929721688167349309406841117 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH4)) = q11EdgeS005G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 3 2 q11EdgeS005G004082P04LogH4 q11EdgeS005G004082P04LogH3 q11EdgeS005G004082P04LogH4_exact hBridge32
theorem q11EdgeS005G004082P04LogH2_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 2 4 = q11EdgeS005G004082P04LogH2 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH2 = N3.frac (71152317137864983578520181058550364336291622159182890807916302688) (353098997831655325261002539183890585673804543232539057099119139065) := by simp only [q11EdgeS005G004082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH3 = N3.frac (10468934567148394969591062111096780856395431) (72685518943961297929721688167349309406841117) := by simp only [q11EdgeS005G004082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72685518943961297929721688167349309406841117 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70619799566331065052200507836778117134760908646507811419823827813 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (10468934567148394969591062111096780856395431 : Int) * (70619799566331065052200507836778117134760908646507811419823827813 : Int) = (106503514306783705263934644354449440306142702535015877618494975 : Int) * 971580042247165485289 * 72685518943961297929721688167349309406841117 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH3) = N3.frac (106503514306783705263934644354449440306142702535015877618494975) (70619799566331065052200507836778117134760908646507811419823827813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70619799566331065052200507836778117134760908646507811419823827813 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (353098997831655325261002539183890585673804543232539057099119139065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70619799566331065052200507836778117134760908646507811419823827813 + (106503514306783705263934644354449440306142702535015877618494975 : Int) * 5) * (353098997831655325261002539183890585673804543232539057099119139065 : Int) = (71152317137864983578520181058550364336291622159182890807916302688 : Int) * 5 * 70619799566331065052200507836778117134760908646507811419823827813 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH3)) = N3.frac (71152317137864983578520181058550364336291622159182890807916302688) (353098997831655325261002539183890585673804543232539057099119139065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353098997831655325261002539183890585673804543232539057099119139065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (353098997831655325261002539183890585673804543232539057099119139065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (71152317137864983578520181058550364336291622159182890807916302688 : Int) * 353098997831655325261002539183890585673804543232539057099119139065 = (71152317137864983578520181058550364336291622159182890807916302688 : Int) * 353098997831655325261002539183890585673804543232539057099119139065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH3)) = q11EdgeS005G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 2 3 q11EdgeS005G004082P04LogH3 q11EdgeS005G004082P04LogH2 q11EdgeS005G004082P04LogH3_exact hBridge32
theorem q11EdgeS005G004082P04LogH1_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 1 5 = q11EdgeS005G004082P04LogH1 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH1 = N3.frac (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237) (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871) := by simp only [q11EdgeS005G004082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH2 = N3.frac (71152317137864983578520181058550364336291622159182890807916302688) (353098997831655325261002539183890585673804543232539057099119139065) := by simp only [q11EdgeS005G004082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (353098997831655325261002539183890585673804543232539057099119139065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68612787846142295000145831035341578827281434206561088769201213623865360662285720542957 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (71152317137864983578520181058550364336291622159182890807916302688 : Int) * (68612787846142295000145831035341578827281434206561088769201213623865360662285720542957 : Int) = (144770640749501945457616815781413230467203469278639771271372528564896755664802241760 : Int) * 971580042247165485289 * 353098997831655325261002539183890585673804543232539057099119139065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH2) = N3.frac (144770640749501945457616815781413230467203469278639771271372528564896755664802241760) (68612787846142295000145831035341578827281434206561088769201213623865360662285720542957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68612787846142295000145831035341578827281434206561088769201213623865360662285720542957 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68612787846142295000145831035341578827281434206561088769201213623865360662285720542957 + (144770640749501945457616815781413230467203469278639771271372528564896755664802241760 : Int) * 3) * (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 : Int) = (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237 : Int) * 3 * 68612787846142295000145831035341578827281434206561088769201213623865360662285720542957 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH2)) = N3.frac (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237) (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237 : Int) * 205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 = (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237 : Int) * 205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH2)) = q11EdgeS005G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 1 4 q11EdgeS005G004082P04LogH2 q11EdgeS005G004082P04LogH1 q11EdgeS005G004082P04LogH2_exact hBridge32
theorem q11EdgeS005G004082P04LogH0_exact : hsum (q11EdgeS005G004082P04LogY ^ 2) 0 6 = q11EdgeS005G004082P04LogH0 := by
  have hBridge1 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge8 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P04LogH0 = N3.frac (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348) (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573) := by simp only [q11EdgeS005G004082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P04LogH1 = N3.frac (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237) (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871) := by simp only [q11EdgeS005G004082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10173290665221333225 : Int) * (69047099768390800836518681482685818518683044614397008083015331209560050929280127268237 : Int) * (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) = (234145405178125404496888127478465124736437659914642815984064261758488425285608390270436413534764778424775 : Int) * 971580042247165485289 * 205838363538426885000437493106024736481844302619683266307603640871596081986857161628871 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH1) = N3.frac (234145405178125404496888127478465124736437659914642815984064261758488425285608390270436413534764778424775) (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 + (234145405178125404496888127478465124736437659914642815984064261758488425285608390270436413534764778424775 : Int) * 1) * (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) = (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348 : Int) * 1 * 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH1)) = N3.frac (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348) (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348 : Int) * 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 = (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348 : Int) * 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P04LogY ^ 2) * q11EdgeS005G004082P04LogH1)) = q11EdgeS005G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 0 5 q11EdgeS005G004082P04LogH1 q11EdgeS005G004082P04LogH0 q11EdgeS005G004082P04LogH1_exact hBridge32
theorem q11EdgeS005G004082P04LogP0_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P04LogP0 := by
  have hBridge1 : q11EdgeS005G004082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P04LogP1_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P04LogP1 := by
  have hBridge1 : q11EdgeS005G004082P04LogP1 = N3.frac (10173290665221333225) (971580042247165485289) := by simp only [q11EdgeS005G004082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10173290665221333225 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 1 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP0 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10173290665221333225 : Int) * 971580042247165485289 = (10173290665221333225 : Int) * 971580042247165485289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP0 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 0 q11EdgeS005G004082P04LogP0 q11EdgeS005G004082P04LogP1 q11EdgeS005G004082P04LogP0_exact hBridge19
theorem q11EdgeS005G004082P04LogP2_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P04LogP2 := by
  have hBridge1 : q11EdgeS005G004082P04LogP2 = N3.frac (103495842959079516688542677646488900625) (943967778493003869217164781394146875413521) := by simp only [q11EdgeS005G004082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP1 = N3.frac (10173290665221333225) (971580042247165485289) := by simp only [q11EdgeS005G004082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (943967778493003869217164781394146875413521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10173290665221333225 : Int) * (10173290665221333225 : Int) * (943967778493003869217164781394146875413521 : Int) = (103495842959079516688542677646488900625 : Int) * 971580042247165485289 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP1 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (103495842959079516688542677646488900625) (943967778493003869217164781394146875413521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943967778493003869217164781394146875413521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (943967778493003869217164781394146875413521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103495842959079516688542677646488900625 : Int) * 943967778493003869217164781394146875413521 = (103495842959079516688542677646488900625 : Int) * 943967778493003869217164781394146875413521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP1 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 1 q11EdgeS005G004082P04LogP1 q11EdgeS005G004082P04LogP2 q11EdgeS005G004082P04LogP1_exact hBridge19
theorem q11EdgeS005G004082P04LogP3_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P04LogP3 := by
  have hBridge1 : q11EdgeS005G004082P04LogP3 = N3.frac (1052893293064816692816489547415246174148057963927035765625) (917140254108195650028578023854261261490401410993607940517192569) := by simp only [q11EdgeS005G004082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP2 = N3.frac (103495842959079516688542677646488900625) (943967778493003869217164781394146875413521) := by simp only [q11EdgeS005G004082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (943967778493003869217164781394146875413521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (917140254108195650028578023854261261490401410993607940517192569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103495842959079516688542677646488900625 : Int) * (10173290665221333225 : Int) * (917140254108195650028578023854261261490401410993607940517192569 : Int) = (1052893293064816692816489547415246174148057963927035765625 : Int) * 943967778493003869217164781394146875413521 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP2 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (1052893293064816692816489547415246174148057963927035765625) (917140254108195650028578023854261261490401410993607940517192569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917140254108195650028578023854261261490401410993607940517192569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (917140254108195650028578023854261261490401410993607940517192569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1052893293064816692816489547415246174148057963927035765625 : Int) * 917140254108195650028578023854261261490401410993607940517192569 = (1052893293064816692816489547415246174148057963927035765625 : Int) * 917140254108195650028578023854261261490401410993607940517192569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP2 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 2 q11EdgeS005G004082P04LogP2 q11EdgeS005G004082P04LogP3 q11EdgeS005G004082P04LogP2_exact hBridge19
theorem q11EdgeS005G004082P04LogP4_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P04LogP4 := by
  have hBridge1 : q11EdgeS005G004082P04LogP4 = N3.frac (10711389509810449169101071683444506746845609262190920992196844881321125390625) (891075166833016818183712091368072452302356288396897256742872904206043644964749617441) := by simp only [q11EdgeS005G004082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP3 = N3.frac (1052893293064816692816489547415246174148057963927035765625) (917140254108195650028578023854261261490401410993607940517192569) := by simp only [q11EdgeS005G004082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (917140254108195650028578023854261261490401410993607940517192569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (891075166833016818183712091368072452302356288396897256742872904206043644964749617441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1052893293064816692816489547415246174148057963927035765625 : Int) * (10173290665221333225 : Int) * (891075166833016818183712091368072452302356288396897256742872904206043644964749617441 : Int) = (10711389509810449169101071683444506746845609262190920992196844881321125390625 : Int) * 917140254108195650028578023854261261490401410993607940517192569 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP3 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (10711389509810449169101071683444506746845609262190920992196844881321125390625) (891075166833016818183712091368072452302356288396897256742872904206043644964749617441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (891075166833016818183712091368072452302356288396897256742872904206043644964749617441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (891075166833016818183712091368072452302356288396897256742872904206043644964749617441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10711389509810449169101071683444506746845609262190920992196844881321125390625 : Int) * 891075166833016818183712091368072452302356288396897256742872904206043644964749617441 = (10711389509810449169101071683444506746845609262190920992196844881321125390625 : Int) * 891075166833016818183712091368072452302356288396897256742872904206043644964749617441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP3 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 3 q11EdgeS005G004082P04LogP3 q11EdgeS005G004082P04LogP4 q11EdgeS005G004082P04LogP3_exact hBridge19
theorem q11EdgeS005G004082P04LogP5_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P04LogP5 := by
  have hBridge1 : q11EdgeS005G004082P04LogP5 = N3.frac (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625) (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449) := by simp only [q11EdgeS005G004082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP4 = N3.frac (10711389509810449169101071683444506746845609262190920992196844881321125390625) (891075166833016818183712091368072452302356288396897256742872904206043644964749617441) := by simp only [q11EdgeS005G004082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (891075166833016818183712091368072452302356288396897256742872904206043644964749617441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10711389509810449169101071683444506746845609262190920992196844881321125390625 : Int) * (10173290665221333225 : Int) * (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 : Int) = (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625 : Int) * 891075166833016818183712091368072452302356288396897256742872904206043644964749617441 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP4 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625) (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625 : Int) * 865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 = (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625 : Int) * 865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP4 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 4 q11EdgeS005G004082P04LogP4 q11EdgeS005G004082P04LogP5 q11EdgeS005G004082P04LogP4_exact hBridge19
theorem q11EdgeS005G004082P04LogP6_exact : (q11EdgeS005G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P04LogP6 := by
  have hBridge1 : q11EdgeS005G004082P04LogP6 = N3.frac (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625) (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761) := by simp only [q11EdgeS005G004082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P04LogP5 = N3.frac (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625) (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449) := by simp only [q11EdgeS005G004082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge10 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge9.trans hBridge8
  have hInt11 : (865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (108970078911704354835910454851977546079866906690098031252759286982520365316147337958961416015625 : Int) * (10173290665221333225 : Int) * (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 : Int) = (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625 : Int) * 865750848237022513236896596541575549285413054973445746755725189773894870088820108587237473015181863325449 * 971580042247165485289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P04LogP5 * (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625) (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625 : Int) * 841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 = (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625 : Int) * 841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P04LogP5 * (q11EdgeS005G004082P04LogY ^ 2)) = q11EdgeS005G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04LogY ^ 2) 5 q11EdgeS005G004082P04LogP5 q11EdgeS005G004082P04LogP6 q11EdgeS005G004082P04LogP5_exact hBridge19
def q11EdgeS005G004082P04LogPositive : QI := ⟨((268156478755 : Rat) / 549755813888), ((536312957513 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P04LogPositive_exact : logPos q11EdgeS005G004082P04LogArgument q11EdgeS005G004082P04LogK = q11EdgeS005G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P04LogArgument q11EdgeS005G004082P04LogK q11EdgeS005G004082P04LogDown q11EdgeS005G004082P04LogUp q11EdgeS005G004082P04LogY q11EdgeS005G004082P04LogH0 q11EdgeS005G004082P04LogP6 q11EdgeS005G004082P04LogPositive
    q11EdgeS005G004082P04LogDown_exact q11EdgeS005G004082P04LogUp_exact q11EdgeS005G004082P04LogY_exact q11EdgeS005G004082P04LogH0_exact q11EdgeS005G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04LogDown = N3.frac (13990309549) (17179869184) := by simp only [q11EdgeS005G004082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P04LogUp = N3.frac (895379811137) (1099511627776) := by simp only [q11EdgeS005G004082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P04LogY = N3.frac (-3189559635) (31170178733) := by simp only [q11EdgeS005G004082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P04LogH0 = N3.frac (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348) (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573) := by simp only [q11EdgeS005G004082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P04LogP6 = N3.frac (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625) (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761) := by simp only [q11EdgeS005G004082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (13990309549 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (31170178733 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-3189559635 : Int) * 1 < (0 : Int) * 31170178733 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082P04LogY) = N3.frac (3189559635) (31170178733) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3189559635) (31170178733))
  have hInt18 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-3189559635 : Int) * (66896960719428858923737926061179782419713242892869965316174903874348393422124756751487721835703768254484348 : Int) * (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) = (-213371845614870848677264032283353574483999987806048670676321485997626747586308640068738963765268841041897684120092980 : Int) * 31170178733 * 66662815314250733519241037933701317294976805232955322500190839612589904996839148361217285422169003476059573 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0) = N3.frac (-213371845614870848677264032283353574483999987806048670676321485997626747586308640068738963765268841041897684120092980) (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-213371845614870848677264032283353574483999987806048670676321485997626747586308640068738963765268841041897684120092980 : Int) * (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) = (-426743691229741697354528064566707148967999975612097341352642971995253495172617280137477927530537682083795368240185960 : Int) * 1 * 2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) = N3.frac (-426743691229741697354528064566707148967999975612097341352642971995253495172617280137477927530537682083795368240185960) (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26218678819236909799310369890210328086680391008695714507513120007788015246548963348312604405340395494284809168006262814179861503612342813 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3189559635 : Int) * (1108584286580873971286047452223903533107522434174243399307067782574654453779693238106103361532561154497929931640625 : Int) * (26218678819236909799310369890210328086680391008695714507513120007788015246548963348312604405340395494284809168006262814179861503612342813 : Int) = (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 31170178733 * 841146245705645687909516610798137000425405645642234582418976596626370562254066730580803577368450487617061466402283873428819761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) = N3.frac (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875) (26218678819236909799310369890210328086680391008695714507513120007788015246548963348312604405340395494284809168006262814179861503612342813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (31170178733 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-3189559635 : Int) * (-3189559635 : Int) * (971580042247165485289 : Int) = (10173290665221333225 : Int) * 31170178733 * 31170178733 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) = N3.frac (10173290665221333225) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082P04LogY ^ 2) = (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogY) := pow_two q11EdgeS005G004082P04LogY
  have hBridge39 : (q11EdgeS005G004082P04LogY ^ 2) = N3.frac (10173290665221333225) (971580042247165485289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 971580042247165485289 - (10173290665221333225 : Int) * 1) * (971580042247165485289 : Int) = (961406751581944152064 : Int) * 1 * 971580042247165485289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2)) = N3.frac (961406751581944152064) (971580042247165485289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26218678819236909799310369890210328086680391008695714507513120007788015246548963348312604405340395494284809168006262814179861503612342813 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (971580042247165485289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (25944146378379788737069521504950365318103156948536229428100234155933062184828868490199699694821046994594579763553695396057206484776255488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (961406751581944152064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 971580042247165485289 * (25944146378379788737069521504950365318103156948536229428100234155933062184828868490199699694821046994594579763553695396057206484776255488 : Int) = (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 26218678819236909799310369890210328086680391008695714507513120007788015246548963348312604405340395494284809168006262814179861503612342813 * (961406751581944152064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))) = N3.frac (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875) (25944146378379788737069521504950365318103156948536229428100234155933062184828868490199699694821046994594579763553695396057206484776255488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (25944146378379788737069521504950365318103156948536229428100234155933062184828868490199699694821046994594579763553695396057206484776255488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * (12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 : Int) = (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 1 * 25944146378379788737069521504950365318103156948536229428100234155933062184828868490199699694821046994594579763553695396057206484776255488 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2)))) = N3.frac (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875) (12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((895379811137 : Int) * 17179869184 - (13990309549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (895379811136 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (13990309549 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 17179869184 * (895379811136 : Int) = (1 : Int) * 1099511627776 * (13990309549 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) / q11EdgeS005G004082P04LogDown) = N3.frac (1) (895379811136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-426743691229741697354528064566707148967999975612097341352642971995253495172617280137477927530537682083795368240185960 : Int) * 12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 - (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009) * (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) = (-205137132971909341650418262928261926392888359880280400116227777401854929477655627187123632591863930726703023094784816694499289196554145095 : Int) * 2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 * 12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) = N3.frac (-205137132971909341650418262928261926392888359880280400116227777401854929477655627187123632591863930726703023094784816694499289196554145095) (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-205137132971909341650418262928261926392888359880280400116227777401854929477655627187123632591863930726703023094784816694499289196554145095 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) * (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Int) = (232321107733305274288286310591092471664953584127310748327262469530535065093130806050664918700598396697414269770077372901398312843591009510789294286178573 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogK : Rat) * L2.lo)) = N3.frac (232321107733305274288286310591092471664953584127310748327262469530535065093130806050664918700598396697414269770077372901398312843591009510789294286178573) (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-426743691229741697354528064566707148967999975612097341352642971995253495172617280137477927530537682083795368240185960 : Int) * 12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 + (3535895692473627781836125992307953691333639670899111303095010369509074219848682734945671129082068796555596001019246826171875 : Int) * 2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009) * (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) = (-205137132971364813713777324249859162990072935011815019606909314261178297880751229757266935450682297372824384500115254910342325185323676345 : Int) * 2077891868190164925771097246901903064321971102200547104134604897333763815782966054470646832058083198881275176965661009 * 12972073189189894368534760752475182659051578474268114714050117077966531092414434245099849847410523497297289881776847698028603242388127744 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) = N3.frac (-205137132971364813713777324249859162990072935011815019606909314261178297880751229757266935450682297372824384500115254910342325185323676345) (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (895379811136 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-205137132971364813713777324249859162990072935011815019606909314261178297880751229757266935450682297372824384500115254910342325185323676345 : Int) * 895379811136 + (1 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) * (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) = (-205137132970249254011464686616730021707888021139136888319633261330482593578759985609094934470953599530867450536159987326361809366739006137 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 * 895379811136 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) / q11EdgeS005G004082P04LogDown)) = N3.frac (-205137132970249254011464686616730021707888021139136888319633261330482593578759985609094934470953599530867450536159987326361809366739006137) (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-205137132970249254011464686616730021707888021139136888319633261330482593578759985609094934470953599530867450536159987326361809366739006137 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288) * (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Int) = (232321107734096865760889357936778204769362570847912831944158854539295031338723638898752287196075235110990520321718569952174494613301529411468025465255667 : Int) * 998849635567621866377176577940589064746971542518644832981859015003422894115911436872688438250610309291891320896817272748202449663885836288 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) / q11EdgeS005G004082P04LogDown)) + ((q11EdgeS005G004082P04LogK : Rat) * L2.hi)) = N3.frac (232321107734096865760889357936778204769362570847912831944158854539295031338723638898752287196075235110990520321718569952174494613301529411468025465255667) (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (536312957510 : Int) * 476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 ≤ (232321107733305274288286310591092471664953584127310748327262469530535065093130806050664918700598396697414269770077372901398312843591009510789294286178573 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (232321107733305274288286310591092471664953584127310748327262469530535065093130806050664918700598396697414269770077372901398312843591009510789294286178573 : Int) * 1099511627776 < ((536312957510 : Int)+1) * 476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogK : Rat) * L2.lo))) = N3.frac (536312957510) 1099511627776 := root129_rdn_cert (536312957510 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((536312957513 : Int)-1) * 476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 < (232321107734096865760889357936778204769362570847912831944158854539295031338723638898752287196075235110990520321718569952174494613301529411468025465255667 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (232321107734096865760889357936778204769362570847912831944158854539295031338723638898752287196075235110990520321718569952174494613301529411468025465255667 : Int) * 1099511627776 ≤ (536312957513 : Int) * 476288621696291859806621827097219974874006053218195358744554049970351645524936407505363673329644350667901668976219784139729714233344000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) / q11EdgeS005G004082P04LogDown)) + ((q11EdgeS005G004082P04LogK : Rat) * L2.hi))) = N3.frac (536312957513) 1099511627776 := root129_rup_cert (536312957513 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082P04LogPositive.lo = N3.frac (268156478755) (549755813888) := by simp only [q11EdgeS005G004082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082P04LogPositive.hi = N3.frac (536312957513) (1099511627776) := by simp only [q11EdgeS005G004082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (536312957510 : Int) * 549755813888 = (268156478755 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogK : Rat) * L2.lo))) = q11EdgeS005G004082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (536312957513 : Int) * 1099511627776 = (536312957513 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082P04LogY * q11EdgeS005G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P04LogY) * q11EdgeS005G004082P04LogP6) / ((1 : Rat) - (q11EdgeS005G004082P04LogY ^ 2))))) + ((q11EdgeS005G004082P04LogUp - q11EdgeS005G004082P04LogDown) / q11EdgeS005G004082P04LogDown)) + ((q11EdgeS005G004082P04LogK : Rat) * L2.hi))) = q11EdgeS005G004082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082P04LogValue : QI := ⟨((268156478755 : Rat) / 549755813888), ((536312957513 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P04LogValue_exact : logI q11EdgeS005G004082P04LogArgument = q11EdgeS005G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P04LogArgument q11EdgeS005G004082P04LogK q11EdgeS005G004082P04LogPositive q11EdgeS005G004082P04LogValue q11EdgeS005G004082P04LogK_exact q11EdgeS005G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04LogArgument = N3.frac (463993589982469366214602661661860335272281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (463993589982469366214602661661860335272281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P04LogPositive.lo = N3.frac (268156478755) (549755813888) := by simp only [q11EdgeS005G004082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P04LogPositive.hi = N3.frac (536312957513) (1099511627776) := by simp only [q11EdgeS005G004082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P04LogValue.lo = N3.frac (268156478755) (549755813888) := by simp only [q11EdgeS005G004082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P04LogValue.hi = N3.frac (536312957513) (1099511627776) := by simp only [q11EdgeS005G004082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (268156478755 : Int) * 549755813888 = (268156478755 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P04LogPositive.lo = q11EdgeS005G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (536312957513 : Int) * 1099511627776 = (536312957513 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P04LogPositive.hi = q11EdgeS005G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P04AtanMagnitude : Rat := ((318456448143026141659 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P04AtanReduced : Rat := ((318456448143026141659 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P04AtanRatio : Rat := ((34767498048552283318 : Rat) / 1522747244618026141659)
def q11EdgeS005G004082P04AtanDown : Rat := ((25104145489 : Rat) / 1099511627776)
def q11EdgeS005G004082P04AtanUp : Rat := ((12552072745 : Rat) / 549755813888)
def q11EdgeS005G004082P04AtanIndex : Nat := 2
theorem q11EdgeS005G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P04AtanArgument = q11EdgeS005G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P04AtanArgument = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (318456448143026141659 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P04AtanMagnitude = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (318456448143026141659 : Int) * 602145398237500000000 = (318456448143026141659 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P04AtanArgument = q11EdgeS005G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P04AtanMagnitude = q11EdgeS005G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P04AtanMagnitude = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (318456448143026141659 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P04AtanReduced = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (318456448143026141659 : Int) * 602145398237500000000 = (318456448143026141659 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P04AtanMagnitude = q11EdgeS005G004082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P04AtanIndex_exact : atIdx q11EdgeS005G004082P04AtanReduced = q11EdgeS005G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P04AtanReduced = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 602145398237500000000 ≤ (318456448143026141659 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 602145398237500000000 ≤ (318456448143026141659 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (318456448143026141659 : Int) * 8 < (5 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G004082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G004082P04AtanIndex]
theorem q11EdgeS005G004082P04AtanRatio_exact : (q11EdgeS005G004082P04AtanReduced - (q11EdgeS005G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P04AtanReduced * ((q11EdgeS005G004082P04AtanIndex : Rat) / 4)) = q11EdgeS005G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P04AtanReduced = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G004082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((318456448143026141659 : Int) * 2 - (1 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (17383749024276141659 : Int) * 602145398237500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P04AtanReduced - ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (17383749024276141659) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (318456448143026141659 : Int) * (1 : Int) * (1204290796475000000000 : Int) = (318456448143026141659 : Int) * 602145398237500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P04AtanReduced * ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (318456448143026141659) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1204290796475000000000 + (318456448143026141659 : Int) * 1) * (1204290796475000000000 : Int) = (1522747244618026141659 : Int) * 1 * 1204290796475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P04AtanReduced * ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1522747244618026141659) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1522747244618026141659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1522747244618026141659 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (17383749024276141659 : Int) * 1204290796475000000000 * (1522747244618026141659 : Int) = (34767498048552283318 : Int) * 602145398237500000000 * (1522747244618026141659 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P04AtanReduced - ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P04AtanReduced * ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34767498048552283318) (1522747244618026141659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P04AtanRatio = N3.frac (34767498048552283318) (1522747244618026141659) := by simp only [q11EdgeS005G004082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1522747244618026141659 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1522747244618026141659 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (34767498048552283318 : Int) * 1522747244618026141659 = (34767498048552283318 : Int) * 1522747244618026141659 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P04AtanReduced - ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P04AtanReduced * ((q11EdgeS005G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P04AtanDown_exact : rdn q11EdgeS005G004082P04AtanRatio = q11EdgeS005G004082P04AtanDown := by
  have hBridge1 : q11EdgeS005G004082P04AtanRatio = N3.frac (34767498048552283318) (1522747244618026141659) := by simp only [q11EdgeS005G004082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1522747244618026141659 : Nat) := by decide +kernel
  have hInt3 : (25104145489 : Int) * 1522747244618026141659 ≤ (34767498048552283318 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (34767498048552283318 : Int) * 1099511627776 < ((25104145489 : Int)+1) * 1522747244618026141659 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P04AtanRatio) = N3.frac (25104145489) 1099511627776 := root129_rdn_cert (25104145489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25104145489 : Int) * 1099511627776 = (25104145489 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P04AtanRatio) = q11EdgeS005G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P04AtanUp_exact : rup q11EdgeS005G004082P04AtanRatio = q11EdgeS005G004082P04AtanUp := by
  have hBridge1 : q11EdgeS005G004082P04AtanRatio = N3.frac (34767498048552283318) (1522747244618026141659) := by simp only [q11EdgeS005G004082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1522747244618026141659 : Nat) := by decide +kernel
  have hInt3 : ((25104145490 : Int)-1) * 1522747244618026141659 < (34767498048552283318 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (34767498048552283318 : Int) * 1099511627776 ≤ (25104145490 : Int) * 1522747244618026141659 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P04AtanRatio) = N3.frac (25104145490) 1099511627776 := root129_rup_cert (25104145490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P04AtanUp = N3.frac (12552072745) (549755813888) := by simp only [q11EdgeS005G004082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25104145490 : Int) * 549755813888 = (12552072745 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P04AtanRatio) = q11EdgeS005G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P04AtanH0 : Rat := ((8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G004082P04AtanH1 : Rat := ((2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G004082P04AtanH2 : Rat := ((1223969273588649260393911895957872731686985519474398269230162832674121894693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082P04AtanH3 : Rat := ((144630021821999799998447708949475178659147219241215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082P04AtanH4 : Rat := ((13292512052674325010325847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P04AtanP1 : Rat := ((630218120732879049121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082P04AtanP2 : Rat := ((397174879700081713585960245680501130872641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082P04AtanP3 : Rat := ((250306806286892809551865776346382355306462986819626313033998561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082P04AtanP4 : Rat := ((157747885064774381257347239051381093062570281488342636428967357433033273930162314881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082P04AtanP5 : Rat := ((99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082P04AtanP6 : Rat := ((62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082P04AtanH6_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 6 0 = q11EdgeS005G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P04AtanH5_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 5 1 = q11EdgeS005G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-630218120732879049121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH6)) = q11EdgeS005G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 5 0 q11EdgeS005G004082P04AtanH6 q11EdgeS005G004082P04AtanH5 q11EdgeS005G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_108499aeea01d540 : q11EdgeS005G004082P04AtanH4 = N3.frac (13292512052674325010325847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanH4_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 4 2 = q11EdgeS005G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH4 = N3.frac (13292512052674325010325847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_108499aeea01d540
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-630218120732879049121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-630218120732879049121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH5) = N3.frac (-630218120732879049121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-630218120732879049121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292512052674325010325847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH5)) = N3.frac (13292512052674325010325847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292512052674325010325847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292512052674325010325847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH5)) = q11EdgeS005G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 4 1 q11EdgeS005G004082P04AtanH5 q11EdgeS005G004082P04AtanH4 q11EdgeS005G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fef897518a973fa0 : q11EdgeS005G004082P04AtanH3 = N3.frac (144630021821999799998447708949475178659147219241215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanH3_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 3 3 = q11EdgeS005G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH3 = N3.frac (144630021821999799998447708949475178659147219241215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fef897518a973fa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH4 = N3.frac (13292512052674325010325847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_108499aeea01d540
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-630218120732879049121 : Int) * (13292512052674325010325847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8377181965655557673869927062405755255728930487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH4) = N3.frac (-8377181965655557673869927062405755255728930487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8377181965655557673869927062405755255728930487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144630021821999799998447708949475178659147219241215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH4)) = N3.frac (144630021821999799998447708949475178659147219241215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144630021821999799998447708949475178659147219241215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144630021821999799998447708949475178659147219241215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH4)) = q11EdgeS005G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 3 2 q11EdgeS005G004082P04AtanH4 q11EdgeS005G004082P04AtanH3 q11EdgeS005G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b12f537501466cfc : q11EdgeS005G004082P04AtanH2 = N3.frac (1223969273588649260393911895957872731686985519474398269230162832674121894693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanH2_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 2 4 = q11EdgeS005G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH2 = N3.frac (1223969273588649260393911895957872731686985519474398269230162832674121894693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b12f537501466cfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH3 = N3.frac (144630021821999799998447708949475178659147219241215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fef897518a973fa0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-630218120732879049121 : Int) * (144630021821999799998447708949475178659147219241215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-91148460554216001462654411393959956292164212081133749622052964332722015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH3) = N3.frac (-91148460554216001462654411393959956292164212081133749622052964332722015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-91148460554216001462654411393959956292164212081133749622052964332722015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223969273588649260393911895957872731686985519474398269230162832674121894693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH3)) = N3.frac (1223969273588649260393911895957872731686985519474398269230162832674121894693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223969273588649260393911895957872731686985519474398269230162832674121894693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223969273588649260393911895957872731686985519474398269230162832674121894693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH3)) = q11EdgeS005G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 2 3 q11EdgeS005G004082P04AtanH3 q11EdgeS005G004082P04AtanH2 q11EdgeS005G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b2aa434d289d0ca3 : q11EdgeS005G004082P04AtanH1 = N3.frac (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanH1_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 1 5 = q11EdgeS005G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH1 = N3.frac (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2aa434d289d0ca3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH2 = N3.frac (1223969273588649260393911895957872731686985519474398269230162832674121894693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b12f537501466cfc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-630218120732879049121 : Int) * (1223969273588649260393911895957872731686985519474398269230162832674121894693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-771367615435825627605811983772476228370092493623071379088780298958809562626466721006252736214853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH2) = N3.frac (-771367615435825627605811983772476228370092493623071379088780298958809562626466721006252736214853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-771367615435825627605811983772476228370092493623071379088780298958809562626466721006252736214853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH2)) = N3.frac (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH2)) = q11EdgeS005G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 1 4 q11EdgeS005G004082P04AtanH2 q11EdgeS005G004082P04AtanH1 q11EdgeS005G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f4c82bf06400fb7 : q11EdgeS005G004082P04AtanH0 = N3.frac (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanH0_exact : hsum (-q11EdgeS005G004082P04AtanDown ^ 2) 0 6 = q11EdgeS005G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge8 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (-630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P04AtanH0 = N3.frac (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f4c82bf06400fb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P04AtanH1 = N3.frac (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2aa434d289d0ca3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-630218120732879049121 : Int) * (2466293658873215319538644258642060216137753630828310877909744276735704973714013368555514957675530427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1554302954870494028602997639709564719028207832143252744362246315574209835003030265751040169597800279188472539789063104667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH1) = N3.frac (-1554302954870494028602997639709564719028207832143252744362246315574209835003030265751040169597800279188472539789063104667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1554302954870494028602997639709564719028207832143252744362246315574209835003030265751040169597800279188472539789063104667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH1)) = N3.frac (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P04AtanDown ^ 2)) * q11EdgeS005G004082P04AtanH1)) = q11EdgeS005G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P04AtanDown ^ 2) 0 5 q11EdgeS005G004082P04AtanH1 q11EdgeS005G004082P04AtanH0 q11EdgeS005G004082P04AtanH1_exact hBridge33
theorem q11EdgeS005G004082P04AtanP0_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5baa1b29241fd5be : q11EdgeS005G004082P04AtanP1 = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP1_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP1 = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5baa1b29241fd5be
  have hBridge2 : q11EdgeS005G004082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP0 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (630218120732879049121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (630218120732879049121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP0 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 0 q11EdgeS005G004082P04AtanP0 q11EdgeS005G004082P04AtanP1 q11EdgeS005G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a506905e451a276f : q11EdgeS005G004082P04AtanP2 = N3.frac (397174879700081713585960245680501130872641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP2_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP2 = N3.frac (397174879700081713585960245680501130872641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a506905e451a276f
  have hBridge2 : q11EdgeS005G004082P04AtanP1 = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5baa1b29241fd5be
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (630218120732879049121 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (397174879700081713585960245680501130872641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP1 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (397174879700081713585960245680501130872641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (397174879700081713585960245680501130872641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (397174879700081713585960245680501130872641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP1 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 1 q11EdgeS005G004082P04AtanP1 q11EdgeS005G004082P04AtanP2 q11EdgeS005G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9a49b488bbc08bf9 : q11EdgeS005G004082P04AtanP3 = N3.frac (250306806286892809551865776346382355306462986819626313033998561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP3_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP3 = N3.frac (250306806286892809551865776346382355306462986819626313033998561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a49b488bbc08bf9
  have hBridge2 : q11EdgeS005G004082P04AtanP2 = N3.frac (397174879700081713585960245680501130872641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a506905e451a276f
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (397174879700081713585960245680501130872641 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (250306806286892809551865776346382355306462986819626313033998561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP2 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (250306806286892809551865776346382355306462986819626313033998561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250306806286892809551865776346382355306462986819626313033998561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (250306806286892809551865776346382355306462986819626313033998561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP2 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 2 q11EdgeS005G004082P04AtanP2 q11EdgeS005G004082P04AtanP3 q11EdgeS005G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09d1746f26dc82b9 : q11EdgeS005G004082P04AtanP4 = N3.frac (157747885064774381257347239051381093062570281488342636428967357433033273930162314881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP4_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP4 = N3.frac (157747885064774381257347239051381093062570281488342636428967357433033273930162314881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09d1746f26dc82b9
  have hBridge2 : q11EdgeS005G004082P04AtanP3 = N3.frac (250306806286892809551865776346382355306462986819626313033998561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a49b488bbc08bf9
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250306806286892809551865776346382355306462986819626313033998561 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (157747885064774381257347239051381093062570281488342636428967357433033273930162314881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP3 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (157747885064774381257347239051381093062570281488342636428967357433033273930162314881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157747885064774381257347239051381093062570281488342636428967357433033273930162314881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (157747885064774381257347239051381093062570281488342636428967357433033273930162314881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP3 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 3 q11EdgeS005G004082P04AtanP3 q11EdgeS005G004082P04AtanP4 q11EdgeS005G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a56dfb07d675e11c : q11EdgeS005G004082P04AtanP5 = N3.frac (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP5_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP5 = N3.frac (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a56dfb07d675e11c
  have hBridge2 : q11EdgeS005G004082P04AtanP4 = N3.frac (157747885064774381257347239051381093062570281488342636428967357433033273930162314881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09d1746f26dc82b9
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157747885064774381257347239051381093062570281488342636428967357433033273930162314881 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP4 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP4 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 4 q11EdgeS005G004082P04AtanP4 q11EdgeS005G004082P04AtanP5 q11EdgeS005G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0485016dd560f177 : q11EdgeS005G004082P04AtanP6 = N3.frac (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanP6_exact : (q11EdgeS005G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P04AtanP6 = N3.frac (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0485016dd560f177
  have hBridge2 : q11EdgeS005G004082P04AtanP5 = N3.frac (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a56dfb07d675e11c
  have hBridge3 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25104145489 : Int) * (25104145489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (630218120732879049121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P04AtanDown ^ 2) = (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanDown) := pow_two q11EdgeS005G004082P04AtanDown
  have hBridge10 : (q11EdgeS005G004082P04AtanDown ^ 2) = N3.frac (630218120732879049121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99415575675108308787289259210437744824328938712948215899517181575118067769181462611842719611175468269601 : Int) * (630218120732879049121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P04AtanP5 * (q11EdgeS005G004082P04AtanDown ^ 2)) = N3.frac (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P04AtanP5 * (q11EdgeS005G004082P04AtanDown ^ 2)) = q11EdgeS005G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P04AtanDown ^ 2) 5 q11EdgeS005G004082P04AtanP5 q11EdgeS005G004082P04AtanP6 q11EdgeS005G004082P04AtanP5_exact hBridge19
def q11EdgeS005G004082P04AtanSeries : QI := ⟨((3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351 : Rat) / (45045 * 2 ^ 520)), ((3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G004082P04AtanShifted : QI := ⟨((7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G004082P04AtanPositive : QI := ⟨((7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G004082P04AtanValue : QI := ⟨((33430357615 : Rat) / 68719476736), ((267442860921 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_45aa30afec24196a : q11EdgeS005G004082P04AtanSeries.lo = N3.frac (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3b453484332284b : q11EdgeS005G004082P04AtanSeries.hi = N3.frac (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanSeries_exact : atser q11EdgeS005G004082P04AtanRatio = q11EdgeS005G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P04AtanRatio q11EdgeS005G004082P04AtanDown q11EdgeS005G004082P04AtanUp q11EdgeS005G004082P04AtanH0 q11EdgeS005G004082P04AtanP6 q11EdgeS005G004082P04AtanSeries
    q11EdgeS005G004082P04AtanDown_exact q11EdgeS005G004082P04AtanUp_exact q11EdgeS005G004082P04AtanH0_exact q11EdgeS005G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04AtanDown = N3.frac (25104145489) (1099511627776) := by simp only [q11EdgeS005G004082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P04AtanUp = N3.frac (12552072745) (549755813888) := by simp only [q11EdgeS005G004082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P04AtanH0 = N3.frac (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f4c82bf06400fb7
  have hBridge7 : q11EdgeS005G004082P04AtanP6 = N3.frac (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0485016dd560f177
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25104145489 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25104145489 : Int) * (8945941524616267769129156933350726579833402364321116219213872424097769800453351709125970108946079785646216018345781001443173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (224580217570053260972399818486749716323997106335793884282022670541635522631011439463585162643247567395064540806874779369561533957796597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) = N3.frac (224580217570053260972399818486749716323997106335793884282022670541635522631011439463585162643247567395064540806874779369561533957796597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25104145489 : Int) * (62653497273544081728895111808509760861550419682291276072416401118921113163300565846070356516509440065232491400627088150070721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) = N3.frac (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat)) = N3.frac (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((224580217570053260972399818486749716323997106335793884282022670541635522631011439463585162643247567395064540806874779369561533957796597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) - ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat))) = N3.frac (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((224580217570053260972399818486749716323997106335793884282022670541635522631011439463585162643247567395064540806874779369561533957796597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1572862510949715458377089542061750944944959721813249351397405833479178015565330420435774608920552213839522114731283806753803245623127569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3529510706736408968281678073527420998089535129973901336209959426756421448276318820077661696815414699226930337130285867750989070912635067629223655264008156906521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) + ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat))) = N3.frac (3529510706736408968281678073527420998089535129973901336209959426756421448276318820077661696815414699226930337130285867750989070912635067629223655264008156906521) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((12552072745 : Int) * 1099511627776 - (25104145489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P04AtanUp - q11EdgeS005G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3529510706736408968281678073527420998089535129973901336209959426756421448276318820077661696815414699226930337130285867750989070912635067629223655264008156906521 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) + ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P04AtanUp - q11EdgeS005G004082P04AtanDown)) = N3.frac (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P04AtanSeries.lo = N3.frac (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45aa30afec24196a
  have hBridge52 : q11EdgeS005G004082P04AtanSeries.hi = N3.frac (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3b453484332284b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) - ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat))) = q11EdgeS005G004082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanH0) + ((q11EdgeS005G004082P04AtanDown * q11EdgeS005G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P04AtanUp - q11EdgeS005G004082P04AtanDown)) = q11EdgeS005G004082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ba5da87336b71a8f : q11EdgeS005G004082P04AtanShifted.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2016d3a2adea26bb : q11EdgeS005G004082P04AtanShifted.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanShifted_exact : atanS q11EdgeS005G004082P04AtanReduced = q11EdgeS005G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P04AtanReduced q11EdgeS005G004082P04AtanRatio q11EdgeS005G004082P04AtanIndex q11EdgeS005G004082P04AtanSeries q11EdgeS005G004082P04AtanShifted
    q11EdgeS005G004082P04AtanIndex_exact q11EdgeS005G004082P04AtanRatio_exact q11EdgeS005G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P04AtanSeries.lo = N3.frac (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45aa30afec24196a
  have hBridge9 : q11EdgeS005G004082P04AtanSeries.hi = N3.frac (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3b453484332284b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3529510706736408968270778136326539469962981899447413402161490855884255630271134797651650993167546959413310419090466440909081182657547270848419798771839882853351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G004082P04AtanSeries.lo) = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3529510706877028131730661943590005045305568306216346939546303052246872173522643690052798039173733887639425332971180271863352832240960521693697196075629997884441 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G004082P04AtanSeries.hi) = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P04AtanShifted.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba5da87336b71a8f
  have hBridge21 : q11EdgeS005G004082P04AtanShifted.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2016d3a2adea26bb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G004082P04AtanSeries.lo) = q11EdgeS005G004082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G004082P04AtanSeries.hi) = q11EdgeS005G004082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6bc329c7d771833c : q11EdgeS005G004082P04AtanPositive.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9f0e25a215e66f4 : q11EdgeS005G004082P04AtanPositive.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P04AtanPositive_exact : atanP q11EdgeS005G004082P04AtanMagnitude = q11EdgeS005G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P04AtanMagnitude q11EdgeS005G004082P04AtanReduced q11EdgeS005G004082P04AtanShifted q11EdgeS005G004082P04AtanPositive
    q11EdgeS005G004082P04AtanReduced_exact q11EdgeS005G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04AtanMagnitude = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (318456448143026141659 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P04AtanShifted.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba5da87336b71a8f
  have hBridge10 : q11EdgeS005G004082P04AtanShifted.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2016d3a2adea26bb
  have hBridge11 : q11EdgeS005G004082P04AtanPositive.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bc329c7d771833c
  have hBridge12 : q11EdgeS005G004082P04AtanPositive.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f0e25a215e66f4
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P04AtanShifted.lo = q11EdgeS005G004082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P04AtanShifted.hi = q11EdgeS005G004082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P04AtanValue_exact : atanI q11EdgeS005G004082P04AtanArgument = q11EdgeS005G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P04AtanArgument q11EdgeS005G004082P04AtanMagnitude q11EdgeS005G004082P04AtanPositive q11EdgeS005G004082P04AtanValue
    q11EdgeS005G004082P04AtanMagnitude_exact q11EdgeS005G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04AtanArgument = N3.frac (318456448143026141659) (602145398237500000000) := by simp only [q11EdgeS005G004082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (318456448143026141659 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P04AtanPositive.lo = N3.frac (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bc329c7d771833c
  have hBridge10 : q11EdgeS005G004082P04AtanPositive.hi = N3.frac (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9f0e25a215e66f4
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (534885721840 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14000282093769013522499480087896028528489884872102597338609179347523971558152087317925169359347802524653395040530184834513896001099297055355715440764241669924392176848667148288 rfl
  have hInt13 : (7173078798873920292615388139262497800454655473157099801761871555100643346837878954366634809357098387217833888356087149719123489004891565523976864696728549638442741479524913463 : Int) * 1099511627776 < ((534885721840 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 744705899499157530974932901463891852669979224298388005618306620065063127752769214546520771534232751232774028122409505347123131011643697653002911762102522075607823151332851711 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P04AtanPositive.lo) = N3.frac (534885721840) 1099511627776 := root129_rdn_cert (534885721840 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((534885721842 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2800056422224848105510099499334990624008270058401227178241436120925247697910753036491919872622025891789909133074736082313909211697621765085295742496246269446031576263406125055 rfl
  have hInt17 : (1434615759777466156217751093820893977522729386171875668209902292833751985928980890659334908693667385509745009165882794040823824345105355464536936302964822574580308140726657781 : Int) * 1099511627776 ≤ (534885721842 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148941176428786105184783098536993452223702760878969890604061072592559239270218270002418153554381163387324680655782785658294614724566385516447928009022568953968423736593874944 rfl
  have hBridge18 : (rup q11EdgeS005G004082P04AtanPositive.hi) = N3.frac (534885721842) 1099511627776 := root129_rup_cert (534885721842 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P04AtanValue.lo = N3.frac (33430357615) (68719476736) := by simp only [q11EdgeS005G004082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P04AtanValue.hi = N3.frac (267442860921) (549755813888) := by simp only [q11EdgeS005G004082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (534885721840 : Int) * 68719476736 = (33430357615 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P04AtanPositive.lo) = q11EdgeS005G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (534885721842 : Int) * 549755813888 = (267442860921 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P04AtanPositive.hi) = q11EdgeS005G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P04 : EV := ⟨⟨((53703654693 : Rat) / 549755813888), ((53703654695 : Rat) / 549755813888)⟩, ⟨((268156478755 : Rat) / 1099511627776), ((536312957513 : Rat) / 2199023255552)⟩, ⟨((33430357615 : Rat) / 68719476736), ((267442860921 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G004082P04AtU_exact : edge q11EdgeS005G004082P04U q11EdgeS005G004082Y = q11EdgeS005G004082P04 := by
  refine q11Edge082_exact q11EdgeS005G004082P04U q11EdgeS005G004082Y q11EdgeS005G004082P04LogArgument q11EdgeS005G004082P04AtanArgument q11EdgeS005G004082P04LogValue q11EdgeS005G004082P04AtanValue q11EdgeS005G004082P04
    q11EdgeS005G004082P04LogArgument_exact q11EdgeS005G004082P04AtanArgument_exact q11EdgeS005G004082P04LogValue_exact q11EdgeS005G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P04U = N3.frac (318456448143026141659) (533749224457869205000) := by simp only [q11EdgeS005G004082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (318456448143026141659 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P04LogValue.lo = N3.frac (268156478755) (549755813888) := by simp only [q11EdgeS005G004082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P04LogValue.hi = N3.frac (536312957513) (1099511627776) := by simp only [q11EdgeS005G004082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (268156478755 : Int) * (1099511627776 : Int) = (268156478755 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) = N3.frac (268156478755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (536312957513 : Int) * (2199023255552 : Int) = (536312957513 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) = N3.frac (536312957513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P04AtanValue.lo = N3.frac (33430357615) (68719476736) := by simp only [q11EdgeS005G004082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P04AtanValue.hi = N3.frac (267442860921) (549755813888) := by simp only [q11EdgeS005G004082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((268156478755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-831355149021 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-831355149021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (318456448143026141659 : Int) * (-831355149021 : Int) * (586863478607849360722053038080000 : Int) = (-264750407902643856720816601165839 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-264750407902643856720816601165839) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (229243546331191156532051968 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (33430357615 : Int) * (229243546331191156532051968 : Int) = (125812099995663848147265625 : Int) * 106749844891573841 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.lo) = N3.frac (125812099995663848147265625) (229243546331191156532051968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (229243546331191156532051968 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-264750407902643856720816601165839 : Int) * 229243546331191156532051968 + (125812099995663848147265625 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (57328568086255594536183398834161 : Int) * 586863478607849360722053038080000 * 229243546331191156532051968 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.lo)) = N3.frac (57328568086255594536183398834161) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((536312957513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1662710298039 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1662710298039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (318456448143026141659 : Int) * (-1662710298039 : Int) * (1173726957215698721444106076160000 : Int) = (-529500815804332344097204123906701 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-529500815804332344097204123906701) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (267442860921 : Int) * (1833948370649529252256415744 : Int) = (1006496799969074193917109375 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.hi) = N3.frac (1006496799969074193917109375) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-529500815804332344097204123906701 : Int) * 1833948370649529252256415744 + (1006496799969074193917109375 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (114657136175875140009745876093299 : Int) * 1173726957215698721444106076160000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.hi)) = N3.frac (114657136175875140009745876093299) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt79 : (107407309386 : Int) * 586863478607849360722053038080000 ≤ (57328568086255594536183398834161 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (57328568086255594536183398834161 : Int) * 1099511627776 < ((107407309386 : Int)+1) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.lo))) = N3.frac (107407309386) 1099511627776 := root129_rdn_cert (107407309386 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt83 : ((107407309390 : Int)-1) * 1173726957215698721444106076160000 < (114657136175875140009745876093299 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (114657136175875140009745876093299 : Int) * 1099511627776 ≤ (107407309390 : Int) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.hi))) = N3.frac (107407309390) 1099511627776 := root129_rup_cert (107407309390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P04.g.lo = N3.frac (53703654693) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (107407309386 : Int) * 549755813888 = (53703654693 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.lo))) = q11EdgeS005G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P04.g.hi = N3.frac (53703654695) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (107407309390 : Int) * 549755813888 = (53703654695 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P04AtanValue.hi))) = q11EdgeS005G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P04.l.lo = N3.frac (268156478755) (1099511627776) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (268156478755 : Int) * 1099511627776 = (268156478755 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.lo) = q11EdgeS005G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P04.l.hi = N3.frac (536312957513) (2199023255552) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (536312957513 : Int) * 2199023255552 = (536312957513 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P04LogValue.hi) = q11EdgeS005G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P04.a.lo = N3.frac (33430357615) (68719476736) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33430357615 : Int) * 68719476736 = (33430357615 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P04AtanValue.lo = q11EdgeS005G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P04.a.hi = N3.frac (267442860921) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (267442860921 : Int) * 549755813888 = (267442860921 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P04AtanValue.hi = q11EdgeS005G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P04_exact : edge (q11EdgeS005G004082X - pinnedEdge 4) q11EdgeS005G004082Y = q11EdgeS005G004082P04 := by
  rw [q11EdgeS005G004082P04U_exact]
  exact q11EdgeS005G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
