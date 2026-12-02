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

def q11EdgeS005G004082P02U : Rat := ((451893754257493442909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082P02LogArgument : Rat := ((566787045755529341265774503913130442382281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082P02AtanArgument : Rat := ((451893754257493442909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082P02U_exact : q11EdgeS005G004082X - pinnedEdge 2 = q11EdgeS005G004082P02U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (16 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (451893754257493442909 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 2) = N3.frac (451893754257493442909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P02U = N3.frac (451893754257493442909) (533749224457869205000) := by simp only [q11EdgeS005G004082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (451893754257493442909 : Int) * 533749224457869205000 = (451893754257493442909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 2) = q11EdgeS005G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P02LogArgument_exact : q11EdgeS005G004082P02U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P02LogArgument := by
  have hBridge1 : q11EdgeS005G004082P02U = N3.frac (451893754257493442909) (533749224457869205000) := by simp only [q11EdgeS005G004082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (451893754257493442909 : Int) * (451893754257493442909 : Int) * (284888234609376841934138048887332025000000 : Int) = (204207965136931873159368253913130442382281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02U * q11EdgeS005G004082P02U) = N3.frac (204207965136931873159368253913130442382281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02U ^ 2) = (q11EdgeS005G004082P02U * q11EdgeS005G004082P02U) := pow_two q11EdgeS005G004082P02U
  have hBridge8 : (q11EdgeS005G004082P02U ^ 2) = N3.frac (204207965136931873159368253913130442382281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((204207965136931873159368253913130442382281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P02U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P02LogArgument = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 = (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P02U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P02AtanArgument_exact : q11EdgeS005G004082P02U / q11EdgeS005G004082Y = q11EdgeS005G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P02U = N3.frac (451893754257493442909) (533749224457869205000) := by simp only [q11EdgeS005G004082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (451893754257493442909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (451893754257493442909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02U / q11EdgeS005G004082Y) = N3.frac (451893754257493442909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P02AtanArgument = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (451893754257493442909 : Int) * 602145398237500000000 = (451893754257493442909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P02U / q11EdgeS005G004082Y) = q11EdgeS005G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P02LogK : Int := 1
def q11EdgeS005G004082P02LogDown : Rat := ((273435715999 : Rat) / 274877906944)
def q11EdgeS005G004082P02LogUp : Rat := ((1093742863997 : Rat) / 1099511627776)
def q11EdgeS005G004082P02LogY : Rat := ((-1442190945 : Rat) / 548313622943)
theorem q11EdgeS005G004082P02LogK_exact : logRed q11EdgeS005G004082P02LogArgument = q11EdgeS005G004082P02LogK := by
  have hBridge1 : q11EdgeS005G004082P02LogArgument = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (3100008131987682771981174189580862024121 : Int) * 566787045755529341265774503913130442382281 + (-6167486886064561428351523605691055770517 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P02LogArgument.num = (566787045755529341265774503913130442382281 : Int) ∧ q11EdgeS005G004082P02LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (3100008131987682771981174189580862024121) (-6167486886064561428351523605691055770517) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 566787045755529341265774503913130442382281 := by decide +kernel
  have hInt6 : (566787045755529341265774503913130442382281 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 566787045755529341265774503913130442382281 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (566787045755529341265774503913130442382281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P02LogArgument / pow2z (1 : Int)) = N3.frac (566787045755529341265774503913130442382281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (566787045755529341265774503913130442382281 : Int) * 3 ≤ (4 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (569776469218753683868276097774664050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 569776469218753683868276097774664050000000 ≤ (566787045755529341265774503913130442382281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 566787045755529341265774503913130442382281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P02LogDown_exact : rdn (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK) = q11EdgeS005G004082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogArgument = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (566787045755529341265774503913130442382281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK) = N3.frac (566787045755529341265774503913130442382281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : (1093742863996 : Int) * 569776469218753683868276097774664050000000 ≤ (566787045755529341265774503913130442382281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (566787045755529341265774503913130442382281 : Int) * 1099511627776 < ((1093742863996 : Int)+1) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK)) = N3.frac (1093742863996) 1099511627776 := root129_rdn_cert (1093742863996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P02LogDown = N3.frac (273435715999) (274877906944) := by simp only [q11EdgeS005G004082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1093742863996 : Int) * 274877906944 = (273435715999 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK)) = q11EdgeS005G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P02LogUp_exact : rup (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK) = q11EdgeS005G004082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogArgument = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (569776469218753683868276097774664050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (566787045755529341265774503913130442382281 : Int) * 1 * (569776469218753683868276097774664050000000 : Int) = (566787045755529341265774503913130442382281 : Int) * 284888234609376841934138048887332025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK) = N3.frac (566787045755529341265774503913130442382281) (569776469218753683868276097774664050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (569776469218753683868276097774664050000000 : Nat) := by decide +kernel
  have hInt17 : ((1093742863997 : Int)-1) * 569776469218753683868276097774664050000000 < (566787045755529341265774503913130442382281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (566787045755529341265774503913130442382281 : Int) * 1099511627776 ≤ (1093742863997 : Int) * 569776469218753683868276097774664050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK)) = N3.frac (1093742863997) 1099511627776 := root129_rup_cert (1093742863997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P02LogUp = N3.frac (1093742863997) (1099511627776) := by simp only [q11EdgeS005G004082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1093742863997 : Int) * 1099511627776 = (1093742863997 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P02LogArgument / pow2z q11EdgeS005G004082P02LogK)) = q11EdgeS005G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P02LogY_exact : logCoordinate q11EdgeS005G004082P02LogDown = q11EdgeS005G004082P02LogY := by
  have hBridge1 : q11EdgeS005G004082P02LogDown = N3.frac (273435715999) (274877906944) := by simp only [q11EdgeS005G004082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((273435715999 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-1442190945 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P02LogDown - (1 : Rat)) = N3.frac (-1442190945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((273435715999 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (548313622943 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P02LogDown + (1 : Rat)) = N3.frac (548313622943) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-1442190945 : Int) * 274877906944 * (548313622943 : Int) = (-1442190945 : Int) * 274877906944 * (548313622943 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P02LogDown - (1 : Rat)) / (q11EdgeS005G004082P02LogDown + (1 : Rat))) = N3.frac (-1442190945) (548313622943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P02LogDown = ((q11EdgeS005G004082P02LogDown - (1 : Rat)) / (q11EdgeS005G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P02LogDown = N3.frac (-1442190945) (548313622943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1442190945 : Int) * 548313622943 = (-1442190945 : Int) * 548313622943 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P02LogDown = q11EdgeS005G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P02LogH0 : Rat := ((189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148 : Rat) / 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173)
def q11EdgeS005G004082P02LogH1 : Rat := ((629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197 : Rat) / 1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231)
def q11EdgeS005G004082P02LogH2 : Rat := ((2092507812172721130722269176452157184534441092263997500505919054160510048 : Rat) / 10462487360130169369918262479629980796497944247625731208381164276406780865)
def q11EdgeS005G004082P02LogH3 : Rat := ((994285638606312225841076799382063559363735120311 : Rat) / 6959962020201663789209430988628579490057169200077)
def q11EdgeS005G004082P02LogH4 : Rat := ((3307144839386158695730964 : Rat) / 29764135081382959222143651)
def q11EdgeS005G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P02LogP1 : Rat := ((2079914721839993025 : Rat) / 300647829104878375981249)
def q11EdgeS005G004082P02LogP2 : Rat := ((4326045250126735558175230332048650625 : Rat) / 90389117145476153106615986865306227143599600001)
def q11EdgeS005G004082P02LogP3 : Rat := ((8997805203084572239063651700080381729812651110661890625 : Rat) / 27175291844493946415372110336701248822072582461365535606184842276381249)
def q11EdgeS005G004082P02LogP4 : Rat := ((18714667506144090018916169592935962802233690209482727854343881883312890625 : Rat) / 8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001)
def q11EdgeS005G004082P02LogP5 : Rat := ((38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625 : Rat) / 2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249)
def q11EdgeS005G004082P02LogP6 : Rat := ((80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625 : Rat) / 738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001)
theorem q11EdgeS005G004082P02LogH6_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 6 0 = q11EdgeS005G004082P02LogH6 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P02LogH5_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 5 1 = q11EdgeS005G004082P02LogH5 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 300647829104878375981249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH6)) = q11EdgeS005G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 5 0 q11EdgeS005G004082P02LogH6 q11EdgeS005G004082P02LogH5 q11EdgeS005G004082P02LogH6_exact hBridge32
theorem q11EdgeS005G004082P02LogH4_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 4 2 = q11EdgeS005G004082P02LogH4 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH4 = N3.frac (3307144839386158695730964) (29764135081382959222143651) := by simp only [q11EdgeS005G004082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3307126120153662135793739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (1 : Int) * (3307126120153662135793739 : Int) = (2079914721839993025 : Int) * 300647829104878375981249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH5) = N3.frac (2079914721839993025) (3307126120153662135793739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3307126120153662135793739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29764135081382959222143651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3307126120153662135793739 + (2079914721839993025 : Int) * 9) * (29764135081382959222143651 : Int) = (3307144839386158695730964 : Int) * 9 * 3307126120153662135793739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH5)) = N3.frac (3307144839386158695730964) (29764135081382959222143651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29764135081382959222143651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29764135081382959222143651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3307144839386158695730964 : Int) * 29764135081382959222143651 = (3307144839386158695730964 : Int) * 29764135081382959222143651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH5)) = q11EdgeS005G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 4 1 q11EdgeS005G004082P02LogH5 q11EdgeS005G004082P02LogH4 q11EdgeS005G004082P02LogH5_exact hBridge32
theorem q11EdgeS005G004082P02LogH3_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 3 3 = q11EdgeS005G004082P02LogH3 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH3 = N3.frac (994285638606312225841076799382063559363735120311) (6959962020201663789209430988628579490057169200077) := by simp only [q11EdgeS005G004082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH4 = N3.frac (3307144839386158695730964) (29764135081382959222143651) := by simp only [q11EdgeS005G004082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29764135081382959222143651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (994280288600237684172775855518368498579595600011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (3307144839386158695730964 : Int) * (994280288600237684172775855518368498579595600011 : Int) = (764286582077381185849123385008683448502900 : Int) * 300647829104878375981249 * 29764135081382959222143651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH4) = N3.frac (764286582077381185849123385008683448502900) (994280288600237684172775855518368498579595600011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (994280288600237684172775855518368498579595600011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6959962020201663789209430988628579490057169200077 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 994280288600237684172775855518368498579595600011 + (764286582077381185849123385008683448502900 : Int) * 7) * (6959962020201663789209430988628579490057169200077 : Int) = (994285638606312225841076799382063559363735120311 : Int) * 7 * 994280288600237684172775855518368498579595600011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH4)) = N3.frac (994285638606312225841076799382063559363735120311) (6959962020201663789209430988628579490057169200077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6959962020201663789209430988628579490057169200077 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6959962020201663789209430988628579490057169200077 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (994285638606312225841076799382063559363735120311 : Int) * 6959962020201663789209430988628579490057169200077 = (994285638606312225841076799382063559363735120311 : Int) * 6959962020201663789209430988628579490057169200077 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH4)) = q11EdgeS005G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 3 2 q11EdgeS005G004082P02LogH4 q11EdgeS005G004082P02LogH3 q11EdgeS005G004082P02LogH4_exact hBridge32
theorem q11EdgeS005G004082P02LogH2_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 2 4 = q11EdgeS005G004082P02LogH2 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH2 = N3.frac (2092507812172721130722269176452157184534441092263997500505919054160510048) (10462487360130169369918262479629980796497944247625731208381164276406780865) := by simp only [q11EdgeS005G004082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH3 = N3.frac (994285638606312225841076799382063559363735120311) (6959962020201663789209430988628579490057169200077) := by simp only [q11EdgeS005G004082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6959962020201663789209430988628579490057169200077 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2092497472026033873983652495925996159299588849525146241676232855281356173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (994285638606312225841076799382063559363735120311 : Int) * (2092497472026033873983652495925996159299588849525146241676232855281356173 : Int) = (2068029337451347723336105232205046970448547770251765937239775830775 : Int) * 300647829104878375981249 * 6959962020201663789209430988628579490057169200077 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH3) = N3.frac (2068029337451347723336105232205046970448547770251765937239775830775) (2092497472026033873983652495925996159299588849525146241676232855281356173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2092497472026033873983652495925996159299588849525146241676232855281356173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10462487360130169369918262479629980796497944247625731208381164276406780865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2092497472026033873983652495925996159299588849525146241676232855281356173 + (2068029337451347723336105232205046970448547770251765937239775830775 : Int) * 5) * (10462487360130169369918262479629980796497944247625731208381164276406780865 : Int) = (2092507812172721130722269176452157184534441092263997500505919054160510048 : Int) * 5 * 2092497472026033873983652495925996159299588849525146241676232855281356173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH3)) = N3.frac (2092507812172721130722269176452157184534441092263997500505919054160510048) (10462487360130169369918262479629980796497944247625731208381164276406780865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10462487360130169369918262479629980796497944247625731208381164276406780865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10462487360130169369918262479629980796497944247625731208381164276406780865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2092507812172721130722269176452157184534441092263997500505919054160510048 : Int) * 10462487360130169369918262479629980796497944247625731208381164276406780865 = (2092507812172721130722269176452157184534441092263997500505919054160510048 : Int) * 10462487360130169369918262479629980796497944247625731208381164276406780865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH3)) = q11EdgeS005G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 2 3 q11EdgeS005G004082P02LogH3 q11EdgeS005G004082P02LogH2 q11EdgeS005G004082P02LogH3_exact hBridge32
theorem q11EdgeS005G004082P02LogH1_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 1 5 = q11EdgeS005G004082P02LogH1 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH1 = N3.frac (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197) (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231) := by simp only [q11EdgeS005G004082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH2 = N3.frac (2092507812172721130722269176452157184534441092263997500505919054160510048) (10462487360130169369918262479629980796497944247625731208381164276406780865) := by simp only [q11EdgeS005G004082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10462487360130169369918262479629980796497944247625731208381164276406780865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (2092507812172721130722269176452157184534441092263997500505919054160510048 : Int) * (629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077 : Int) = (870447560820647528280021773540841520142280768103955201876921069485049424482608455752483040 : Int) * 300647829104878375981249 * 10462487360130169369918262479629980796497944247625731208381164276406780865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH2) = N3.frac (870447560820647528280021773540841520142280768103955201876921069485049424482608455752483040) (629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077 + (870447560820647528280021773540841520142280768103955201876921069485049424482608455752483040 : Int) * 3) * (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 : Int) = (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197 : Int) * 3 * 629104822372073052304604146717016053105757173620812720490347847310871720070279033232434338400077 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH2)) = N3.frac (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197) (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197 : Int) * 1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 = (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197 : Int) * 1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH2)) = q11EdgeS005G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 1 4 q11EdgeS005G004082P02LogH2 q11EdgeS005G004082P02LogH1 q11EdgeS005G004082P02LogH2_exact hBridge32
theorem q11EdgeS005G004082P02LogH0_exact : hsum (q11EdgeS005G004082P02LogY ^ 2) 0 6 = q11EdgeS005G004082P02LogH0 := by
  have hBridge1 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge8 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P02LogH0 = N3.frac (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148) (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173) := by simp only [q11EdgeS005G004082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P02LogH1 = N3.frac (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197) (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231) := by simp only [q11EdgeS005G004082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2079914721839993025 : Int) * (629107433714755514247188986782336675630317600463117032355953478074080175218552481057801595849197 : Int) * (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) = (436163271000765855098232692675194449725226510613262598688912009325043441259348159379185708596345099558743810616975 : Int) * 300647829104878375981249 * 1887314467116219156913812440151048159317271520862438161471043541932615160210837099697303015200231 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH1) = N3.frac (436163271000765855098232692675194449725226510613262598688912009325043441259348159379185708596345099558743810616975) (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 + (436163271000765855098232692675194449725226510613262598688912009325043441259348159379185708596345099558743810616975 : Int) * 1) * (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) = (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148 : Int) * 1 * 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH1)) = N3.frac (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148) (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148 : Int) * 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 = (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148 : Int) * 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P02LogY ^ 2) * q11EdgeS005G004082P02LogH1)) = q11EdgeS005G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 0 5 q11EdgeS005G004082P02LogH1 q11EdgeS005G004082P02LogH0 q11EdgeS005G004082P02LogH1_exact hBridge32
theorem q11EdgeS005G004082P02LogP0_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P02LogP0 := by
  have hBridge1 : q11EdgeS005G004082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P02LogP1_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P02LogP1 := by
  have hBridge1 : q11EdgeS005G004082P02LogP1 = N3.frac (2079914721839993025) (300647829104878375981249) := by simp only [q11EdgeS005G004082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2079914721839993025 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 1 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP0 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2079914721839993025 : Int) * 300647829104878375981249 = (2079914721839993025 : Int) * 300647829104878375981249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP0 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 0 q11EdgeS005G004082P02LogP0 q11EdgeS005G004082P02LogP1 q11EdgeS005G004082P02LogP0_exact hBridge19
theorem q11EdgeS005G004082P02LogP2_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P02LogP2 := by
  have hBridge1 : q11EdgeS005G004082P02LogP2 = N3.frac (4326045250126735558175230332048650625) (90389117145476153106615986865306227143599600001) := by simp only [q11EdgeS005G004082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP1 = N3.frac (2079914721839993025) (300647829104878375981249) := by simp only [q11EdgeS005G004082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (90389117145476153106615986865306227143599600001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2079914721839993025 : Int) * (2079914721839993025 : Int) * (90389117145476153106615986865306227143599600001 : Int) = (4326045250126735558175230332048650625 : Int) * 300647829104878375981249 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP1 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (4326045250126735558175230332048650625) (90389117145476153106615986865306227143599600001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90389117145476153106615986865306227143599600001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (90389117145476153106615986865306227143599600001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4326045250126735558175230332048650625 : Int) * 90389117145476153106615986865306227143599600001 = (4326045250126735558175230332048650625 : Int) * 90389117145476153106615986865306227143599600001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP1 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 1 q11EdgeS005G004082P02LogP1 q11EdgeS005G004082P02LogP2 q11EdgeS005G004082P02LogP1_exact hBridge19
theorem q11EdgeS005G004082P02LogP3_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P02LogP3 := by
  have hBridge1 : q11EdgeS005G004082P02LogP3 = N3.frac (8997805203084572239063651700080381729812651110661890625) (27175291844493946415372110336701248822072582461365535606184842276381249) := by simp only [q11EdgeS005G004082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP2 = N3.frac (4326045250126735558175230332048650625) (90389117145476153106615986865306227143599600001) := by simp only [q11EdgeS005G004082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (90389117145476153106615986865306227143599600001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27175291844493946415372110336701248822072582461365535606184842276381249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4326045250126735558175230332048650625 : Int) * (2079914721839993025 : Int) * (27175291844493946415372110336701248822072582461365535606184842276381249 : Int) = (8997805203084572239063651700080381729812651110661890625 : Int) * 90389117145476153106615986865306227143599600001 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP2 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (8997805203084572239063651700080381729812651110661890625) (27175291844493946415372110336701248822072582461365535606184842276381249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27175291844493946415372110336701248822072582461365535606184842276381249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27175291844493946415372110336701248822072582461365535606184842276381249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8997805203084572239063651700080381729812651110661890625 : Int) * 27175291844493946415372110336701248822072582461365535606184842276381249 = (8997805203084572239063651700080381729812651110661890625 : Int) * 27175291844493946415372110336701248822072582461365535606184842276381249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP2 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 2 q11EdgeS005G004082P02LogP2 q11EdgeS005G004082P02LogP3 q11EdgeS005G004082P02LogP2_exact hBridge19
theorem q11EdgeS005G004082P02LogP4_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P02LogP4 := by
  have hBridge1 : q11EdgeS005G004082P02LogP4 = N3.frac (18714667506144090018916169592935962802233690209482727854343881883312890625) (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001) := by simp only [q11EdgeS005G004082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP3 = N3.frac (8997805203084572239063651700080381729812651110661890625) (27175291844493946415372110336701248822072582461365535606184842276381249) := by simp only [q11EdgeS005G004082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (27175291844493946415372110336701248822072582461365535606184842276381249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8997805203084572239063651700080381729812651110661890625 : Int) * (2079914721839993025 : Int) * (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 : Int) = (18714667506144090018916169592935962802233690209482727854343881883312890625 : Int) * 27175291844493946415372110336701248822072582461365535606184842276381249 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP3 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (18714667506144090018916169592935962802233690209482727854343881883312890625) (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18714667506144090018916169592935962802233690209482727854343881883312890625 : Int) * 8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 = (18714667506144090018916169592935962802233690209482727854343881883312890625 : Int) * 8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP3 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 3 q11EdgeS005G004082P02LogP3 q11EdgeS005G004082P02LogP4 q11EdgeS005G004082P02LogP3_exact hBridge19
theorem q11EdgeS005G004082P02LogP5_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P02LogP5 := by
  have hBridge1 : q11EdgeS005G004082P02LogP5 = N3.frac (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625) (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249) := by simp only [q11EdgeS005G004082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP4 = N3.frac (18714667506144090018916169592935962802233690209482727854343881883312890625) (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001) := by simp only [q11EdgeS005G004082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18714667506144090018916169592935962802233690209482727854343881883312890625 : Int) * (2079914721839993025 : Int) * (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 : Int) = (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625 : Int) * 8170192498338611068890962944376831858516326930140424941433088926115217143769857574447199200001 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP4 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625) (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625 : Int) * 2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 = (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625 : Int) * 2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP4 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 4 q11EdgeS005G004082P02LogP4 q11EdgeS005G004082P02LogP5 q11EdgeS005G004082P02LogP4_exact hBridge19
theorem q11EdgeS005G004082P02LogP6_exact : (q11EdgeS005G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P02LogP6 := by
  have hBridge1 : q11EdgeS005G004082P02LogP6 = N3.frac (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625) (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001) := by simp only [q11EdgeS005G004082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P02LogP5 = N3.frac (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625) (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249) := by simp only [q11EdgeS005G004082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge10 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge9.trans hBridge8
  have hInt11 : (2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38924912460369640947848089862141787160457561974392453655462863981009762193407082642587890625 : Int) * (2079914721839993025 : Int) * (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 : Int) = (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625 : Int) * 2456350637994466045417374394410903274690614863777197587518463907940815809295724667869111058107330198295144646176781249 * 300647829104878375981249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P02LogP5 * (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625) (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625 : Int) * 738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 = (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625 : Int) * 738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P02LogP5 * (q11EdgeS005G004082P02LogY ^ 2)) = q11EdgeS005G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02LogY ^ 2) 5 q11EdgeS005G004082P02LogP5 q11EdgeS005G004082P02LogP6 q11EdgeS005G004082P02LogP5_exact hBridge19
def q11EdgeS005G004082P02LogPositive : QI := ⟨((189084858623 : Rat) / 274877906944), ((378169717247 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082P02LogPositive_exact : logPos q11EdgeS005G004082P02LogArgument q11EdgeS005G004082P02LogK = q11EdgeS005G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P02LogArgument q11EdgeS005G004082P02LogK q11EdgeS005G004082P02LogDown q11EdgeS005G004082P02LogUp q11EdgeS005G004082P02LogY q11EdgeS005G004082P02LogH0 q11EdgeS005G004082P02LogP6 q11EdgeS005G004082P02LogPositive
    q11EdgeS005G004082P02LogDown_exact q11EdgeS005G004082P02LogUp_exact q11EdgeS005G004082P02LogY_exact q11EdgeS005G004082P02LogH0_exact q11EdgeS005G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02LogDown = N3.frac (273435715999) (274877906944) := by simp only [q11EdgeS005G004082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P02LogUp = N3.frac (1093742863997) (1099511627776) := by simp only [q11EdgeS005G004082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P02LogY = N3.frac (-1442190945) (548313622943) := by simp only [q11EdgeS005G004082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P02LogH0 = N3.frac (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148) (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173) := by simp only [q11EdgeS005G004082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P02LogP6 = N3.frac (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625) (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001) := by simp only [q11EdgeS005G004082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (273435715999 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (548313622943 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-1442190945 : Int) * 1 < (0 : Int) * 548313622943 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082P02LogY) = N3.frac (1442190945) (548313622943) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1442190945) (548313622943))
  have hInt18 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-1442190945 : Int) * (189139435288844886262992926602332227345627069737354827501520409823452142359212058774080930659973021613825696499422773148 : Int) * (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) = (-272775180915985554478043287344933154159544745322096660474729708780071728351306568498787318894985965715748706299785721160834744860 : Int) * 548313622943 * 189138999125573885497137828369639552151177344510844214238921720911442817315770799425921551474264425268726137755612156173 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0) = N3.frac (-272775180915985554478043287344933154159544745322096660474729708780071728351306568498787318894985965715748706299785721160834744860) (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-272775180915985554478043287344933154159544745322096660474729708780071728351306568498787318894985965715748706299785721160834744860 : Int) * (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) = (-545550361831971108956086574689866308319089490644193320949459417560143456702613136997574637789971931431497412599571442321669489720 : Int) * 1 * 103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) = N3.frac (-545550361831971108956086574689866308319089490644193320949459417560143456702613136997574637789971931431497412599571442321669489720) (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (404927684226309577263731083345145016144216215489517594512768547318843193742010126149653850671108434739873936834179991515980685210545261300463685182022943 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1442190945 : Int) * (80960498472655800274359722693946347948056785022127597256302362546147427721348573033352785652647786699462890625 : Int) * (404927684226309577263731083345145016144216215489517594512768547318843193742010126149653850671108434739873936834179991515980685210545261300463685182022943 : Int) = (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 548313622943 * 738496486833419196322313475577310039316901830342779936442153660836630266269525189832857365449009288194299462556404623347641590041910798800001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) = N3.frac (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625) (404927684226309577263731083345145016144216215489517594512768547318843193742010126149653850671108434739873936834179991515980685210545261300463685182022943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (548313622943 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-1442190945 : Int) * (-1442190945 : Int) * (300647829104878375981249 : Int) = (2079914721839993025 : Int) * 548313622943 * 548313622943 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) = N3.frac (2079914721839993025) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082P02LogY ^ 2) = (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogY) := pow_two q11EdgeS005G004082P02LogY
  have hBridge39 : (q11EdgeS005G004082P02LogY ^ 2) = N3.frac (2079914721839993025) (300647829104878375981249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 300647829104878375981249 - (2079914721839993025 : Int) * 1) * (300647829104878375981249 : Int) = (300645749190156535988224 : Int) * 1 * 300647829104878375981249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2)) = N3.frac (300645749190156535988224) (300647829104878375981249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (404927684226309577263731083345145016144216215489517594512768547318843193742010126149653850671108434739873936834179991515980685210545261300463685182022943 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (300647829104878375981249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (404924882892090034045835080406074297601039082503814944834204901308632779321137853307594802421835266813304385468920257109414524242170559868760271007776768 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (300645749190156535988224 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 300647829104878375981249 * (404924882892090034045835080406074297601039082503814944834204901308632779321137853307594802421835266813304385468920257109414524242170559868760271007776768 : Int) = (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 404927684226309577263731083345145016144216215489517594512768547318843193742010126149653850671108434739873936834179991515980685210545261300463685182022943 * (300645749190156535988224 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))) = N3.frac (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625) (404924882892090034045835080406074297601039082503814944834204901308632779321137853307594802421835266813304385468920257109414524242170559868760271007776768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (404924882892090034045835080406074297601039082503814944834204901308632779321137853307594802421835266813304385468920257109414524242170559868760271007776768 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * (202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 : Int) = (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 1 * 404924882892090034045835080406074297601039082503814944834204901308632779321137853307594802421835266813304385468920257109414524242170559868760271007776768 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2)))) = N3.frac (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625) (202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082P02LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1093742863997 : Int) * 274877906944 - (273435715999 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1093742863996 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (273435715999 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (1093742863996 : Int) = (1 : Int) * 1099511627776 * (273435715999 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) / q11EdgeS005G004082P02LogDown) = N3.frac (1) (1093742863996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-545550361831971108956086574689866308319089490644193320949459417560143456702613136997574637789971931431497412599571442321669489720 : Int) * 202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 - (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139) * (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) = (-82008698626966966605776547713365993735591079641579904601189243033924388753639170810656661298177393012552647802026014270009610487078981213557578334606765 : Int) * 103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 * 202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) = N3.frac (-82008698626966966605776547713365993735591079641579904601189243033924388753639170810656661298177393012552647802026014270009610487078981213557578334606765) (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-82008698626966966605776547713365993735591079641579904601189243033924388753639170810656661298177393012552647802026014270009610487078981213557578334606765 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) * (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Int) = (5113546431831805840916355918816006875338164787380771857875846314040057302121477459903511036190476537303796674839222370888578603484116139988687311453232748655739882318703 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogK : Rat) * L2.lo)) = N3.frac (5113546431831805840916355918816006875338164787380771857875846314040057302121477459903511036190476537303796674839222370888578603484116139988687311453232748655739882318703) (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-545550361831971108956086574689866308319089490644193320949459417560143456702613136997574637789971931431497412599571442321669489720 : Int) * 202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 + (116760497799950525257410107741920429326506825704724045397646111446160964894770895217372570458774553252256817222900390625 : Int) * 103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139) * (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) = (-82008698626966966605776547713348012618929887260690263444596987287808106702480643307665423797014684223958853084162538894158959205878133663705251674450515 : Int) * 103707489850356326160965087330372389827040039011643045260813236194729535227785181483834430435357389845074904947259400081989551877139 * 202462441446045017022917540203037148800519541251907472417102450654316389660568926653797401210917633406652192734460128554707262121085279934380135503888384 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) = N3.frac (-82008698626966966605776547713348012618929887260690263444596987287808106702480643307665423797014684223958853084162538894158959205878133663705251674450515) (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1093742863996 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-82008698626966966605776547713348012618929887260690263444596987287808106702480643307665423797014684223958853084162538894158959205878133663705251674450515 : Int) * 1093742863996 + (1 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) * (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) = (-82008698612713517733535512359490275598714419682818261395394713923934806228231464383869671317446888019202148077553923744757751904094938658073014392973907 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 * 1093742863996 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) / q11EdgeS005G004082P02LogDown)) = N3.frac (-82008698612713517733535512359490275598714419682818261395394713923934806228231464383869671317446888019202148077553923744757751904094938658073014392973907) (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-82008698612713517733535512359490275598714419682818261395394713923934806228231464383869671317446888019202148077553923744757751904094938658073014392973907 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568) * (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Int) = (5113546431838602414978622575379394357241069922799852355457058612331447939472286840972298301960718423607551910328930674482006298483590413886905954224456019336619127329937 : Int) * 15589607991345466310764650595633860457640004676396875376116888700382362003863807352342399893240657772312218840553429898712459183323566554947270433799405568 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) / q11EdgeS005G004082P02LogDown)) + ((q11EdgeS005G004082P02LogK : Rat) * L2.hi)) = N3.frac (5113546431838602414978622575379394357241069922799852355457058612331447939472286840972298301960718423607551910328930674482006298483590413886905954224456019336619127329937) (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (756339434492 : Int) * 7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 ≤ (5113546431831805840916355918816006875338164787380771857875846314040057302121477459903511036190476537303796674839222370888578603484116139988687311453232748655739882318703 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (5113546431831805840916355918816006875338164787380771857875846314040057302121477459903511036190476537303796674839222370888578603484116139988687311453232748655739882318703 : Int) * 1099511627776 < ((756339434492 : Int)+1) * 7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogK : Rat) * L2.lo))) = N3.frac (756339434492) 1099511627776 := root129_rdn_cert (756339434492 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((756339434494 : Int)-1) * 7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 < (5113546431838602414978622575379394357241069922799852355457058612331447939472286840972298301960718423607551910328930674482006298483590413886905954224456019336619127329937 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5113546431838602414978622575379394357241069922799852355457058612331447939472286840972298301960718423607551910328930674482006298483590413886905954224456019336619127329937 : Int) * 1099511627776 ≤ (756339434494 : Int) * 7433704372093899875051808641259126881427767122457921684320873594466382028514770198985290476436928640514478130604472112041692344342978742097506729984000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) / q11EdgeS005G004082P02LogDown)) + ((q11EdgeS005G004082P02LogK : Rat) * L2.hi))) = N3.frac (756339434494) 1099511627776 := root129_rup_cert (756339434494 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082P02LogPositive.lo = N3.frac (189084858623) (274877906944) := by simp only [q11EdgeS005G004082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082P02LogPositive.hi = N3.frac (378169717247) (549755813888) := by simp only [q11EdgeS005G004082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (756339434492 : Int) * 274877906944 = (189084858623 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogK : Rat) * L2.lo))) = q11EdgeS005G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (756339434494 : Int) * 549755813888 = (378169717247 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082P02LogY * q11EdgeS005G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P02LogY) * q11EdgeS005G004082P02LogP6) / ((1 : Rat) - (q11EdgeS005G004082P02LogY ^ 2))))) + ((q11EdgeS005G004082P02LogUp - q11EdgeS005G004082P02LogDown) / q11EdgeS005G004082P02LogDown)) + ((q11EdgeS005G004082P02LogK : Rat) * L2.hi))) = q11EdgeS005G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082P02LogValue : QI := ⟨((189084858623 : Rat) / 274877906944), ((378169717247 : Rat) / 549755813888)⟩
theorem q11EdgeS005G004082P02LogValue_exact : logI q11EdgeS005G004082P02LogArgument = q11EdgeS005G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P02LogArgument q11EdgeS005G004082P02LogK q11EdgeS005G004082P02LogPositive q11EdgeS005G004082P02LogValue q11EdgeS005G004082P02LogK_exact q11EdgeS005G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02LogArgument = N3.frac (566787045755529341265774503913130442382281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (566787045755529341265774503913130442382281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P02LogPositive.lo = N3.frac (189084858623) (274877906944) := by simp only [q11EdgeS005G004082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P02LogPositive.hi = N3.frac (378169717247) (549755813888) := by simp only [q11EdgeS005G004082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P02LogValue.lo = N3.frac (189084858623) (274877906944) := by simp only [q11EdgeS005G004082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P02LogValue.hi = N3.frac (378169717247) (549755813888) := by simp only [q11EdgeS005G004082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (189084858623 : Int) * 274877906944 = (189084858623 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P02LogPositive.lo = q11EdgeS005G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (378169717247 : Int) * 549755813888 = (378169717247 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P02LogPositive.hi = q11EdgeS005G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P02AtanMagnitude : Rat := ((451893754257493442909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P02AtanReduced : Rat := ((451893754257493442909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082P02AtanRatio : Rat := ((1138822317473771636 : Rat) / 3764262855722480328727)
def q11EdgeS005G004082P02AtanDown : Rat := ((166320529 : Rat) / 549755813888)
def q11EdgeS005G004082P02AtanUp : Rat := ((332641059 : Rat) / 1099511627776)
def q11EdgeS005G004082P02AtanIndex : Nat := 3
theorem q11EdgeS005G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P02AtanArgument = q11EdgeS005G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P02AtanArgument = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (451893754257493442909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P02AtanMagnitude = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (451893754257493442909 : Int) * 602145398237500000000 = (451893754257493442909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P02AtanArgument = q11EdgeS005G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P02AtanMagnitude = q11EdgeS005G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P02AtanMagnitude = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (451893754257493442909 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P02AtanReduced = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (451893754257493442909 : Int) * 602145398237500000000 = (451893754257493442909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P02AtanMagnitude = q11EdgeS005G004082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P02AtanIndex_exact : atIdx q11EdgeS005G004082P02AtanReduced = q11EdgeS005G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P02AtanReduced = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 602145398237500000000 ≤ (451893754257493442909 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 602145398237500000000 ≤ (451893754257493442909 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 602145398237500000000 ≤ (451893754257493442909 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082P02AtanIndex]
theorem q11EdgeS005G004082P02AtanRatio_exact : (q11EdgeS005G004082P02AtanReduced - (q11EdgeS005G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P02AtanReduced * ((q11EdgeS005G004082P02AtanIndex : Rat) / 4)) = q11EdgeS005G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P02AtanReduced = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G004082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((451893754257493442909 : Int) * 4 - (3 : Int) * 602145398237500000000) * (602145398237500000000 : Int) = (284705579368442909 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P02AtanReduced - ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (284705579368442909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (451893754257493442909 : Int) * (3 : Int) * (2408581592950000000000 : Int) = (1355681262772480328727 : Int) * 602145398237500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P02AtanReduced * ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1355681262772480328727) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2408581592950000000000 + (1355681262772480328727 : Int) * 1) * (2408581592950000000000 : Int) = (3764262855722480328727 : Int) * 1 * 2408581592950000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P02AtanReduced * ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3764262855722480328727) (2408581592950000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2408581592950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3764262855722480328727 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3764262855722480328727 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (284705579368442909 : Int) * 2408581592950000000000 * (3764262855722480328727 : Int) = (1138822317473771636 : Int) * 602145398237500000000 * (3764262855722480328727 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P02AtanReduced - ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P02AtanReduced * ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1138822317473771636) (3764262855722480328727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P02AtanRatio = N3.frac (1138822317473771636) (3764262855722480328727) := by simp only [q11EdgeS005G004082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3764262855722480328727 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3764262855722480328727 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1138822317473771636 : Int) * 3764262855722480328727 = (1138822317473771636 : Int) * 3764262855722480328727 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P02AtanReduced - ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P02AtanReduced * ((q11EdgeS005G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P02AtanDown_exact : rdn q11EdgeS005G004082P02AtanRatio = q11EdgeS005G004082P02AtanDown := by
  have hBridge1 : q11EdgeS005G004082P02AtanRatio = N3.frac (1138822317473771636) (3764262855722480328727) := by simp only [q11EdgeS005G004082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3764262855722480328727 : Nat) := by decide +kernel
  have hInt3 : (332641058 : Int) * 3764262855722480328727 ≤ (1138822317473771636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1138822317473771636 : Int) * 1099511627776 < ((332641058 : Int)+1) * 3764262855722480328727 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P02AtanRatio) = N3.frac (332641058) 1099511627776 := root129_rdn_cert (332641058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (332641058 : Int) * 549755813888 = (166320529 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P02AtanRatio) = q11EdgeS005G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P02AtanUp_exact : rup q11EdgeS005G004082P02AtanRatio = q11EdgeS005G004082P02AtanUp := by
  have hBridge1 : q11EdgeS005G004082P02AtanRatio = N3.frac (1138822317473771636) (3764262855722480328727) := by simp only [q11EdgeS005G004082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3764262855722480328727 : Nat) := by decide +kernel
  have hInt3 : ((332641059 : Int)-1) * 3764262855722480328727 < (1138822317473771636 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1138822317473771636 : Int) * 1099511627776 ≤ (332641059 : Int) * 3764262855722480328727 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P02AtanRatio) = N3.frac (332641059) 1099511627776 := root129_rup_cert (332641059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P02AtanUp = N3.frac (332641059) (1099511627776) := by simp only [q11EdgeS005G004082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (332641059 : Int) * 1099511627776 = (332641059 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P02AtanRatio) = q11EdgeS005G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P02AtanH0 : Rat := ((8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G004082P02AtanH1 : Rat := ((9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G004082P02AtanH2 : Rat := ((19131639622537040390543779343173605384784071578821614534461459092676042917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G004082P02AtanH3 : Rat := ((9043040737227805747121090740224550259953219650559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G004082P02AtanH4 : Rat := ((3324545754977564928883415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P02AtanP1 : Rat := ((27662518366839841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G004082P02AtanP2 : Rat := ((765214922395751544130744944905281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G004082P02AtanP3 : Rat := ((21167771845352400675529361916278302758165042100321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G004082P02AtanP4 : Rat := ((585553877457136058103394386317046759256178019626012964118061688961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G004082P02AtanP5 : Rat := ((16197894889932311739043468942610217921603699834210559875450710817002519004644695201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G004082P02AtanP6 : Rat := ((448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G004082P02AtanH6_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 6 0 = q11EdgeS005G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P02AtanH5_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 5 1 = q11EdgeS005G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-27662518366839841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH6)) = q11EdgeS005G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 5 0 q11EdgeS005G004082P02AtanH6 q11EdgeS005G004082P02AtanH5 q11EdgeS005G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_01004154cf4bb0b2 : q11EdgeS005G004082P02AtanH4 = N3.frac (3324545754977564928883415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanH4_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 4 2 = q11EdgeS005G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH4 = N3.frac (3324545754977564928883415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01004154cf4bb0b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27662518366839841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-27662518366839841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH5) = N3.frac (-27662518366839841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-27662518366839841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324545754977564928883415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH5)) = N3.frac (3324545754977564928883415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324545754977564928883415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324545754977564928883415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH5)) = q11EdgeS005G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 4 1 q11EdgeS005G004082P02AtanH5 q11EdgeS005G004082P02AtanH4 q11EdgeS005G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_adfafd7cea2c3859 : q11EdgeS005G004082P02AtanH3 = N3.frac (9043040737227805747121090740224550259953219650559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanH3_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 3 3 = q11EdgeS005G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH3 = N3.frac (9043040737227805747121090740224550259953219650559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adfafd7cea2c3859
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH4 = N3.frac (3324545754977564928883415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_01004154cf4bb0b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27662518366839841 : Int) * (3324545754977564928883415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-91965308008466315594601064417738266137015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH4) = N3.frac (-91965308008466315594601064417738266137015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-91965308008466315594601064417738266137015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043040737227805747121090740224550259953219650559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH4)) = N3.frac (9043040737227805747121090740224550259953219650559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043040737227805747121090740224550259953219650559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043040737227805747121090740224550259953219650559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH4)) = q11EdgeS005G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 3 2 q11EdgeS005G004082P02AtanH4 q11EdgeS005G004082P02AtanH3 q11EdgeS005G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_36e9a6682fee1d9d : q11EdgeS005G004082P02AtanH2 = N3.frac (19131639622537040390543779343173605384784071578821614534461459092676042917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanH2_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 2 4 = q11EdgeS005G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH2 = N3.frac (19131639622537040390543779343173605384784071578821614534461459092676042917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36e9a6682fee1d9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH3 = N3.frac (9043040737227805747121090740224550259953219650559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_adfafd7cea2c3859
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-27662518366839841 : Int) * (9043040737227805747121090740224550259953219650559 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-250153280485645072781411661833882080498406939399289811611139121119 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH3) = N3.frac (-250153280485645072781411661833882080498406939399289811611139121119) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-250153280485645072781411661833882080498406939399289811611139121119 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131639622537040390543779343173605384784071578821614534461459092676042917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH3)) = N3.frac (19131639622537040390543779343173605384784071578821614534461459092676042917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131639622537040390543779343173605384784071578821614534461459092676042917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131639622537040390543779343173605384784071578821614534461459092676042917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH3)) = q11EdgeS005G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 2 3 q11EdgeS005G004082P02AtanH3 q11EdgeS005G004082P02AtanH2 q11EdgeS005G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d1fb9db4c34a91d0 : q11EdgeS005G004082P02AtanH1 = N3.frac (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanH1_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 1 5 = q11EdgeS005G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH1 = N3.frac (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1fb9db4c34a91d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH2 = N3.frac (19131639622537040390543779343173605384784071578821614534461459092676042917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_36e9a6682fee1d9d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27662518366839841 : Int) * (19131639622537040390543779343173605384784071578821614534461459092676042917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-529229332446191722670932239346225953870376140913373968156141775642545379545568854181456197 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH2) = N3.frac (-529229332446191722670932239346225953870376140913373968156141775642545379545568854181456197) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-529229332446191722670932239346225953870376140913373968156141775642545379545568854181456197 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH2)) = N3.frac (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH2)) = q11EdgeS005G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 1 4 q11EdgeS005G004082P02AtanH2 q11EdgeS005G004082P02AtanH1 q11EdgeS005G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af202eb0869b01a9 : q11EdgeS005G004082P02AtanH0 = N3.frac (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanH0_exact : hsum (-q11EdgeS005G004082P02AtanDown ^ 2) 0 6 = q11EdgeS005G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge8 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (-27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P02AtanH0 = N3.frac (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af202eb0869b01a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P02AtanH1 = N3.frac (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1fb9db4c34a91d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-27662518366839841 : Int) * (9636972230491961089613941667449919608329216923850163576035535972899879760878994810980056796714683 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-266582921326709383251831632318948527934563297664181991224730496546857862731523090180610895479891348829577634085403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH1) = N3.frac (-266582921326709383251831632318948527934563297664181991224730496546857862731523090180610895479891348829577634085403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-266582921326709383251831632318948527934563297664181991224730496546857862731523090180610895479891348829577634085403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH1)) = N3.frac (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P02AtanDown ^ 2)) * q11EdgeS005G004082P02AtanH1)) = q11EdgeS005G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P02AtanDown ^ 2) 0 5 q11EdgeS005G004082P02AtanH1 q11EdgeS005G004082P02AtanH0 q11EdgeS005G004082P02AtanH1_exact hBridge33
theorem q11EdgeS005G004082P02AtanP0_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d3d4ddc5b052deb3 : q11EdgeS005G004082P02AtanP1 = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP1_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP1 = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3d4ddc5b052deb3
  have hBridge2 : q11EdgeS005G004082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP0 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27662518366839841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (27662518366839841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP0 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 0 q11EdgeS005G004082P02AtanP0 q11EdgeS005G004082P02AtanP1 q11EdgeS005G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39afbdcf7fdba9ad : q11EdgeS005G004082P02AtanP2 = N3.frac (765214922395751544130744944905281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP2_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP2 = N3.frac (765214922395751544130744944905281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39afbdcf7fdba9ad
  have hBridge2 : q11EdgeS005G004082P02AtanP1 = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d3d4ddc5b052deb3
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27662518366839841 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (765214922395751544130744944905281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP1 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (765214922395751544130744944905281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (765214922395751544130744944905281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (765214922395751544130744944905281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP1 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 1 q11EdgeS005G004082P02AtanP1 q11EdgeS005G004082P02AtanP2 q11EdgeS005G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_420a172fdf41fcd7 : q11EdgeS005G004082P02AtanP3 = N3.frac (21167771845352400675529361916278302758165042100321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP3_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP3 = N3.frac (21167771845352400675529361916278302758165042100321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_420a172fdf41fcd7
  have hBridge2 : q11EdgeS005G004082P02AtanP2 = N3.frac (765214922395751544130744944905281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39afbdcf7fdba9ad
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (765214922395751544130744944905281 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (21167771845352400675529361916278302758165042100321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP2 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (21167771845352400675529361916278302758165042100321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21167771845352400675529361916278302758165042100321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (21167771845352400675529361916278302758165042100321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP2 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 2 q11EdgeS005G004082P02AtanP2 q11EdgeS005G004082P02AtanP3 q11EdgeS005G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_994d9501742e9bcf : q11EdgeS005G004082P02AtanP4 = N3.frac (585553877457136058103394386317046759256178019626012964118061688961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP4_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP4 = N3.frac (585553877457136058103394386317046759256178019626012964118061688961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_994d9501742e9bcf
  have hBridge2 : q11EdgeS005G004082P02AtanP3 = N3.frac (21167771845352400675529361916278302758165042100321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_420a172fdf41fcd7
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21167771845352400675529361916278302758165042100321 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (585553877457136058103394386317046759256178019626012964118061688961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP3 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (585553877457136058103394386317046759256178019626012964118061688961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585553877457136058103394386317046759256178019626012964118061688961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (585553877457136058103394386317046759256178019626012964118061688961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP3 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 3 q11EdgeS005G004082P02AtanP3 q11EdgeS005G004082P02AtanP4 q11EdgeS005G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_38d94ad054bdd1f8 : q11EdgeS005G004082P02AtanP5 = N3.frac (16197894889932311739043468942610217921603699834210559875450710817002519004644695201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP5_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP5 = N3.frac (16197894889932311739043468942610217921603699834210559875450710817002519004644695201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38d94ad054bdd1f8
  have hBridge2 : q11EdgeS005G004082P02AtanP4 = N3.frac (585553877457136058103394386317046759256178019626012964118061688961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_994d9501742e9bcf
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585553877457136058103394386317046759256178019626012964118061688961 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (16197894889932311739043468942610217921603699834210559875450710817002519004644695201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP4 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (16197894889932311739043468942610217921603699834210559875450710817002519004644695201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16197894889932311739043468942610217921603699834210559875450710817002519004644695201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (16197894889932311739043468942610217921603699834210559875450710817002519004644695201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP4 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 4 q11EdgeS005G004082P02AtanP4 q11EdgeS005G004082P02AtanP5 q11EdgeS005G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_804ce5ff9dc993fe : q11EdgeS005G004082P02AtanP6 = N3.frac (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanP6_exact : (q11EdgeS005G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P02AtanP6 = N3.frac (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_804ce5ff9dc993fe
  have hBridge2 : q11EdgeS005G004082P02AtanP5 = N3.frac (16197894889932311739043468942610217921603699834210559875450710817002519004644695201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38d94ad054bdd1f8
  have hBridge3 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (166320529 : Int) * (166320529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (27662518366839841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P02AtanDown ^ 2) = (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanDown) := pow_two q11EdgeS005G004082P02AtanDown
  have hBridge10 : (q11EdgeS005G004082P02AtanDown ^ 2) = N3.frac (27662518366839841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16197894889932311739043468942610217921603699834210559875450710817002519004644695201 : Int) * (27662518366839841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P02AtanP5 * (q11EdgeS005G004082P02AtanDown ^ 2)) = N3.frac (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P02AtanP5 * (q11EdgeS005G004082P02AtanDown ^ 2)) = q11EdgeS005G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P02AtanDown ^ 2) 5 q11EdgeS005G004082P02AtanP5 q11EdgeS005G004082P02AtanP6 q11EdgeS005G004082P02AtanP5_exact hBridge19
def q11EdgeS005G004082P02AtanSeries : QI := ⟨((5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231 : Rat) / (45045 * 2 ^ 507)), ((5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G004082P02AtanShifted : QI := ⟨((1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G004082P02AtanPositive : QI := ⟨((1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G004082P02AtanValue : QI := ⟨((176967398163 : Rat) / 274877906944), ((353934796327 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f4c35f3cf85d70c9 : q11EdgeS005G004082P02AtanSeries.lo = N3.frac (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17fb6c85e2a4747b : q11EdgeS005G004082P02AtanSeries.hi = N3.frac (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanSeries_exact : atser q11EdgeS005G004082P02AtanRatio = q11EdgeS005G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P02AtanRatio q11EdgeS005G004082P02AtanDown q11EdgeS005G004082P02AtanUp q11EdgeS005G004082P02AtanH0 q11EdgeS005G004082P02AtanP6 q11EdgeS005G004082P02AtanSeries
    q11EdgeS005G004082P02AtanDown_exact q11EdgeS005G004082P02AtanUp_exact q11EdgeS005G004082P02AtanH0_exact q11EdgeS005G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02AtanDown = N3.frac (166320529) (549755813888) := by simp only [q11EdgeS005G004082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P02AtanUp = N3.frac (332641059) (1099511627776) := by simp only [q11EdgeS005G004082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P02AtanH0 = N3.frac (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af202eb0869b01a9
  have hBridge7 : q11EdgeS005G004082P02AtanP6 = N3.frac (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_804ce5ff9dc993fe
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (166320529 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (166320529 : Int) * (8737788627529518383405616680776215478465955046055119788902222320595034713189358693664137504072383412613928993552805430757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (1453273626820893460643246987917924288996445751750106886448585945636973768271017415100968298006058463476773942976140188677577110453 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) = N3.frac (1453273626820893460643246987917924288996445751750106886448585945636973768271017415100968298006058463476773942976140188677577110453) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (166320529 : Int) * (448074564896893778220383001520535759235855402866898340538261191319445447457510132865514367028303041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) = N3.frac (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat)) = N3.frac (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1453273626820893460643246987917924288996445751750106886448585945636973768271017415100968298006058463476773942976140188677577110453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) - ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat))) = N3.frac (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1453273626820893460643246987917924288996445751750106886448585945636973768271017415100968298006058463476773942976140188677577110453 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (74523998665096203650422779395503311839524106372330648587545746080420374807774790321052635381247519751428689 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (5709925033893513430058940391626722021335677034988393733560961944265242946365413176466391945784181927960237464699326332217223377763254648740891199163495001 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) + ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat))) = N3.frac (5709925033893513430058940391626722021335677034988393733560961944265242946365413176466391945784181927960237464699326332217223377763254648740891199163495001) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((332641059 : Int) * 549755813888 - (166320529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P02AtanUp - q11EdgeS005G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5709925033893513430058940391626722021335677034988393733560961944265242946365413176466391945784181927960237464699326332217223377763254648740891199163495001 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) + ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P02AtanUp - q11EdgeS005G004082P02AtanDown)) = N3.frac (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P02AtanSeries.lo = N3.frac (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4c35f3cf85d70c9
  have hBridge52 : q11EdgeS005G004082P02AtanSeries.hi = N3.frac (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17fb6c85e2a4747b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) - ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat))) = q11EdgeS005G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanH0) + ((q11EdgeS005G004082P02AtanDown * q11EdgeS005G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P02AtanUp - q11EdgeS005G004082P02AtanDown)) = q11EdgeS005G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78c994d1307ea670 : q11EdgeS005G004082P02AtanShifted.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82a8b2ae860ad3af : q11EdgeS005G004082P02AtanShifted.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanShifted_exact : atanS q11EdgeS005G004082P02AtanReduced = q11EdgeS005G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P02AtanReduced q11EdgeS005G004082P02AtanRatio q11EdgeS005G004082P02AtanIndex q11EdgeS005G004082P02AtanSeries q11EdgeS005G004082P02AtanShifted
    q11EdgeS005G004082P02AtanIndex_exact q11EdgeS005G004082P02AtanRatio_exact q11EdgeS005G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P02AtanSeries.lo = N3.frac (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4c35f3cf85d70c9
  have hBridge9 : q11EdgeS005G004082P02AtanSeries.hi = N3.frac (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17fb6c85e2a4747b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (5709925033893513430058940391626722021335676518537082984444270646835381735527462128564334785532787216268217127386128914337926452868491456695579321762680231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G004082P02AtanSeries.lo) = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (5709925051058938655764979217625751222511601869271304297079470915267528743035929530853152487571192232219880511683506521714752836787357928095571474019676761 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G004082P02AtanSeries.hi) = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P02AtanShifted.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c994d1307ea670
  have hBridge21 : q11EdgeS005G004082P02AtanShifted.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a8b2ae860ad3af
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G004082P02AtanSeries.lo) = q11EdgeS005G004082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G004082P02AtanSeries.hi) = q11EdgeS005G004082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_786430b47df595ae : q11EdgeS005G004082P02AtanPositive.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_533f39e4e27bed9f : q11EdgeS005G004082P02AtanPositive.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P02AtanPositive_exact : atanP q11EdgeS005G004082P02AtanMagnitude = q11EdgeS005G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P02AtanMagnitude q11EdgeS005G004082P02AtanReduced q11EdgeS005G004082P02AtanShifted q11EdgeS005G004082P02AtanPositive
    q11EdgeS005G004082P02AtanReduced_exact q11EdgeS005G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02AtanMagnitude = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (451893754257493442909 : Int) * 1 ≤ (1 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P02AtanShifted.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78c994d1307ea670
  have hBridge10 : q11EdgeS005G004082P02AtanShifted.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_82a8b2ae860ad3af
  have hBridge11 : q11EdgeS005G004082P02AtanPositive.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_786430b47df595ae
  have hBridge12 : q11EdgeS005G004082P02AtanPositive.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533f39e4e27bed9f
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P02AtanShifted.lo = q11EdgeS005G004082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P02AtanShifted.hi = q11EdgeS005G004082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P02AtanValue_exact : atanI q11EdgeS005G004082P02AtanArgument = q11EdgeS005G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P02AtanArgument q11EdgeS005G004082P02AtanMagnitude q11EdgeS005G004082P02AtanPositive q11EdgeS005G004082P02AtanValue
    q11EdgeS005G004082P02AtanMagnitude_exact q11EdgeS005G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02AtanArgument = N3.frac (451893754257493442909) (602145398237500000000) := by simp only [q11EdgeS005G004082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (451893754257493442909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P02AtanPositive.lo = N3.frac (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_786430b47df595ae
  have hBridge10 : q11EdgeS005G004082P02AtanPositive.hi = N3.frac (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533f39e4e27bed9f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (707869592652 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1469408095803170714034797929070150522368062132500715973374038117751609388724873689281306675690530293261695522835731546602841562545163435248033783086178689764621507574628352 rfl
  have hInt13 : (1158798462127009604498796280954975025940992621885681748123883933660269305078615114521686309970952260039289001393205012789110549783568946600759994865922540956496350818055927 : Int) * 1099511627776 < ((707869592652 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 330517196343822822766277875295074133535241590204482432903731165401348946956871492905178935989405653501752849802524598399724249480097887140725781431197310235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P02AtanPositive.lo) = N3.frac (707869592652) 1099511627776 := root129_rdn_cert (707869592652 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((707869592654 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1469408097782209501878531142582852794087483782327465306571132762516682006247050311423426789765555958670557263146046510853113917033179753640239769724370031232610485170864127 rfl
  have hInt17 : (1158798462128646627017390986866361734024109455951797596607972814801152312914777648228427908300496005211552664375366189733891960267100344155770036736169332862266763214604553 : Int) * 1099511627776 ≤ (707869592654 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 330517194364784034922544661782371861815819940377733099706636520636276329434694870763058821914379988092891109492209634149451894992081568748519794793005968767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS005G004082P02AtanPositive.hi) = N3.frac (707869592654) 1099511627776 := root129_rup_cert (707869592654 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P02AtanValue.lo = N3.frac (176967398163) (274877906944) := by simp only [q11EdgeS005G004082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P02AtanValue.hi = N3.frac (353934796327) (549755813888) := by simp only [q11EdgeS005G004082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (707869592652 : Int) * 274877906944 = (176967398163 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P02AtanPositive.lo) = q11EdgeS005G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (707869592654 : Int) * 549755813888 = (353934796327 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P02AtanPositive.hi) = q11EdgeS005G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P02 : EV := ⟨⟨((187860720203 : Rat) / 1099511627776), ((11741295013 : Rat) / 68719476736)⟩, ⟨((189084858623 : Rat) / 549755813888), ((378169717247 : Rat) / 1099511627776)⟩, ⟨((176967398163 : Rat) / 274877906944), ((353934796327 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G004082P02AtU_exact : edge q11EdgeS005G004082P02U q11EdgeS005G004082Y = q11EdgeS005G004082P02 := by
  refine q11Edge082_exact q11EdgeS005G004082P02U q11EdgeS005G004082Y q11EdgeS005G004082P02LogArgument q11EdgeS005G004082P02AtanArgument q11EdgeS005G004082P02LogValue q11EdgeS005G004082P02AtanValue q11EdgeS005G004082P02
    q11EdgeS005G004082P02LogArgument_exact q11EdgeS005G004082P02AtanArgument_exact q11EdgeS005G004082P02LogValue_exact q11EdgeS005G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P02U = N3.frac (451893754257493442909) (533749224457869205000) := by simp only [q11EdgeS005G004082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (451893754257493442909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P02LogValue.lo = N3.frac (189084858623) (274877906944) := by simp only [q11EdgeS005G004082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P02LogValue.hi = N3.frac (378169717247) (549755813888) := by simp only [q11EdgeS005G004082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (189084858623 : Int) * (549755813888 : Int) = (189084858623 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) = N3.frac (189084858623) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (378169717247 : Int) * (1099511627776 : Int) = (378169717247 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) = N3.frac (378169717247) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P02AtanValue.lo = N3.frac (176967398163) (274877906944) := by simp only [q11EdgeS005G004082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P02AtanValue.hi = N3.frac (353934796327) (549755813888) := by simp only [q11EdgeS005G004082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((189084858623 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-360670955265 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-360670955265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (451893754257493442909 : Int) * (-360670955265 : Int) * (58686347860784936072205303808000 : Int) = (-32596990405267464167692554093177 : Int) * 533749224457869205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-32596990405267464167692554093177) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (176967398163 : Int) * (916974185324764626128207872 : Int) = (666000652761961630860703125 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.lo) = N3.frac (666000652761961630860703125) (916974185324764626128207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (58686347860784936072205303808000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-32596990405267464167692554093177 : Int) * 916974185324764626128207872 + (666000652761961630860703125 : Int) * 58686347860784936072205303808000) * (58686347860784936072205303808000 : Int) = (10027051371498080207392445906823 : Int) * 58686347860784936072205303808000 * 916974185324764626128207872 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.lo)) = N3.frac (10027051371498080207392445906823) (58686347860784936072205303808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((378169717247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-721341910529 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-721341910529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (451893754257493442909 : Int) * (-721341910529 : Int) * (586863478607849360722053038080000 : Int) = (-325969904052222747922668047488861 : Int) * 533749224457869205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-325969904052222747922668047488861) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (353934796327 : Int) * (1833948370649529252256415744 : Int) = (1332001305527686670460390625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.hi) = N3.frac (1332001305527686670460390625) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-325969904052222747922668047488861 : Int) * 1833948370649529252256415744 + (1332001305527686670460390625 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (100270513716636986624656952511139 : Int) * 586863478607849360722053038080000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.hi)) = N3.frac (100270513716636986624656952511139) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58686347860784936072205303808000 : Nat) := by decide +kernel
  have hInt79 : (187860720203 : Int) * 58686347860784936072205303808000 ≤ (10027051371498080207392445906823 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10027051371498080207392445906823 : Int) * 1099511627776 < ((187860720203 : Int)+1) * 58686347860784936072205303808000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.lo))) = N3.frac (187860720203) 1099511627776 := root129_rdn_cert (187860720203 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt83 : ((187860720208 : Int)-1) * 586863478607849360722053038080000 < (100270513716636986624656952511139 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (100270513716636986624656952511139 : Int) * 1099511627776 ≤ (187860720208 : Int) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.hi))) = N3.frac (187860720208) 1099511627776 := root129_rup_cert (187860720208 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P02.g.lo = N3.frac (187860720203) (1099511627776) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (187860720203 : Int) * 1099511627776 = (187860720203 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.lo))) = q11EdgeS005G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P02.g.hi = N3.frac (11741295013) (68719476736) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (187860720208 : Int) * 68719476736 = (11741295013 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P02AtanValue.hi))) = q11EdgeS005G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P02.l.lo = N3.frac (189084858623) (549755813888) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (189084858623 : Int) * 549755813888 = (189084858623 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.lo) = q11EdgeS005G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P02.l.hi = N3.frac (378169717247) (1099511627776) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (378169717247 : Int) * 1099511627776 = (378169717247 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P02LogValue.hi) = q11EdgeS005G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P02.a.lo = N3.frac (176967398163) (274877906944) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (176967398163 : Int) * 274877906944 = (176967398163 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P02AtanValue.lo = q11EdgeS005G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P02.a.hi = N3.frac (353934796327) (549755813888) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (353934796327 : Int) * 549755813888 = (353934796327 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P02AtanValue.hi = q11EdgeS005G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P02_exact : edge (q11EdgeS005G004082X - pinnedEdge 2) q11EdgeS005G004082Y = q11EdgeS005G004082P02 := by
  rw [q11EdgeS005G004082P02U_exact]
  exact q11EdgeS005G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
