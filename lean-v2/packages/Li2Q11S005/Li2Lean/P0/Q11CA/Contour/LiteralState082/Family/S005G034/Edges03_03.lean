/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G034.Coordinates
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

def q11EdgeS005G034082P03U : Rat := ((-50304788867156837989689 : Rat) / 69015143017488181101250)
def q11EdgeS005G034082P03LogArgument : Rat := ((2974780766091738760745615740389735686870316721 : Rat) / 4763089965724347639331168935730117662751562500)
def q11EdgeS005G034082P03AtanArgument : Rat := ((-50304788867156837989689 : Rat) / 21076265872362500000000)
theorem q11EdgeS005G034082P03U_exact : q11EdgeS005G034082X - pinnedEdge 3 = q11EdgeS005G034082P03U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 32 - (20 : Int) * 276060572069952724405000) * (69015143017488181101250 : Int) = (-50304788867156837989689 : Int) * 276060572069952724405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X - pinnedEdge 3) = N3.frac (-50304788867156837989689) (69015143017488181101250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082P03U = N3.frac (-50304788867156837989689) (69015143017488181101250) := by simp only [q11EdgeS005G034082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-50304788867156837989689 : Int) * 69015143017488181101250 = (-50304788867156837989689 : Int) * 69015143017488181101250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X - pinnedEdge 3) = q11EdgeS005G034082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082P03LogArgument_exact : q11EdgeS005G034082P03U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082P03LogArgument := by
  have hBridge1 : q11EdgeS005G034082P03U = N3.frac (-50304788867156837989689) (69015143017488181101250) := by simp only [q11EdgeS005G034082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-50304788867156837989689 : Int) * (-50304788867156837989689 : Int) * (4763089965724347639331168935730117662751562500 : Int) = (2530571782969226547604284334139735686870316721 : Int) * 69015143017488181101250 * 69015143017488181101250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03U * q11EdgeS005G034082P03U) = N3.frac (2530571782969226547604284334139735686870316721) (4763089965724347639331168935730117662751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03U ^ 2) = (q11EdgeS005G034082P03U * q11EdgeS005G034082P03U) := pow_two q11EdgeS005G034082P03U
  have hBridge8 : (q11EdgeS005G034082P03U ^ 2) = N3.frac (2530571782969226547604284334139735686870316721) (4763089965724347639331168935730117662751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2530571782969226547604284334139735686870316721 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 4763089965724347639331168935730117662751562500) * (4763089965724347639331168935730117662751562500 : Int) = (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082P03U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082P03LogArgument = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := by simp only [q11EdgeS005G034082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 = (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082P03U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082P03AtanArgument_exact : q11EdgeS005G034082P03U / q11EdgeS005G034082Y = q11EdgeS005G034082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G034082P03U = N3.frac (-50304788867156837989689) (69015143017488181101250) := by simp only [q11EdgeS005G034082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-50304788867156837989689 : Int) * 55212114413990544881 * (21076265872362500000000 : Int) = (-50304788867156837989689 : Int) * 69015143017488181101250 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03U / q11EdgeS005G034082Y) = N3.frac (-50304788867156837989689) (21076265872362500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082P03AtanArgument = N3.frac (-50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-50304788867156837989689 : Int) * 21076265872362500000000 = (-50304788867156837989689 : Int) * 21076265872362500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P03U / q11EdgeS005G034082Y) = q11EdgeS005G034082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082P03LogK : Int := -1
def q11EdgeS005G034082P03LogDown : Rat := ((1373396709253 : Rat) / 1099511627776)
def q11EdgeS005G034082P03LogUp : Rat := ((686698354627 : Rat) / 549755813888)
def q11EdgeS005G034082P03LogY : Rat := ((273885081477 : Rat) / 2472908337029)
theorem q11EdgeS005G034082P03LogK_exact : logRed q11EdgeS005G034082P03LogArgument = q11EdgeS005G034082P03LogK := by
  have hBridge1 : q11EdgeS005G034082P03LogArgument = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := by simp only [q11EdgeS005G034082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4763089965724347639331168935730117662751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1426625653922499745183152103774541565392403681 : Int) * 2974780766091738760745615740389735686870316721 + (-890996933973786497726644175953855977149243492 : Int) * 4763089965724347639331168935730117662751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082P03LogArgument.num = (2974780766091738760745615740389735686870316721 : Int) ∧ q11EdgeS005G034082P03LogArgument.den = (4763089965724347639331168935730117662751562500 : Nat) := N3.canonical hInt2 (1426625653922499745183152103774541565392403681) (-890996933973786497726644175953855977149243492) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 2974780766091738760745615740389735686870316721 := by decide +kernel
  have hInt6 : (2974780766091738760745615740389735686870316721 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2974780766091738760745615740389735686870316721 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 151 ≤ 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hInt9 : (4763089965724347639331168935730117662751562500 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 4763089965724347639331168935730117662751562500 = 151 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2974780766091738760745615740389735686870316721 : Int) * 1 * (4763089965724347639331168935730117662751562500 : Int) = (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P03LogArgument / pow2z (0 : Int)) = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4763089965724347639331168935730117662751562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2974780766091738760745615740389735686870316721 : Int) * 3 ≤ (4 : Int) * 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4763089965724347639331168935730117662751562500 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (2974780766091738760745615740389735686870316721 : Int) * 3 < (2 : Int) * 4763089965724347639331168935730117662751562500 := by decide +kernel
  have hBridge46 : (q11EdgeS005G034082P03LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 151 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2974780766091738760745615740389735686870316721 : Int) - (Nat.log2 4763089965724347639331168935730117662751562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G034082P03LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G034082P03LogDown_exact : rdn (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK) = q11EdgeS005G034082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G034082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G034082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G034082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082P03LogArgument = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := by simp only [q11EdgeS005G034082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2381544982862173819665584467865058831375781250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2974780766091738760745615740389735686870316721 : Int) * 2 * (2381544982862173819665584467865058831375781250 : Int) = (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK) = N3.frac (2974780766091738760745615740389735686870316721) (2381544982862173819665584467865058831375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (2381544982862173819665584467865058831375781250 : Nat) := by decide +kernel
  have hInt18 : (1373396709253 : Int) * 2381544982862173819665584467865058831375781250 ≤ (2974780766091738760745615740389735686870316721 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (2974780766091738760745615740389735686870316721 : Int) * 1099511627776 < ((1373396709253 : Int)+1) * 2381544982862173819665584467865058831375781250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK)) = N3.frac (1373396709253) 1099511627776 := root129_rdn_cert (1373396709253 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P03LogDown = N3.frac (1373396709253) (1099511627776) := by simp only [q11EdgeS005G034082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1373396709253 : Int) * 1099511627776 = (1373396709253 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK)) = q11EdgeS005G034082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G034082P03LogUp_exact : rup (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK) = q11EdgeS005G034082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G034082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G034082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G034082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G034082P03LogArgument = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := by simp only [q11EdgeS005G034082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (4763089965724347639331168935730117662751562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2381544982862173819665584467865058831375781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2974780766091738760745615740389735686870316721 : Int) * 2 * (2381544982862173819665584467865058831375781250 : Int) = (2974780766091738760745615740389735686870316721 : Int) * 4763089965724347639331168935730117662751562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK) = N3.frac (2974780766091738760745615740389735686870316721) (2381544982862173819665584467865058831375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (2381544982862173819665584467865058831375781250 : Nat) := by decide +kernel
  have hInt25 : ((1373396709254 : Int)-1) * 2381544982862173819665584467865058831375781250 < (2974780766091738760745615740389735686870316721 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (2974780766091738760745615740389735686870316721 : Int) * 1099511627776 ≤ (1373396709254 : Int) * 2381544982862173819665584467865058831375781250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK)) = N3.frac (1373396709254) 1099511627776 := root129_rup_cert (1373396709254 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G034082P03LogUp = N3.frac (686698354627) (549755813888) := by simp only [q11EdgeS005G034082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1373396709254 : Int) * 549755813888 = (686698354627 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G034082P03LogArgument / pow2z q11EdgeS005G034082P03LogK)) = q11EdgeS005G034082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G034082P03LogY_exact : logCoordinate q11EdgeS005G034082P03LogDown = q11EdgeS005G034082P03LogY := by
  have hBridge1 : q11EdgeS005G034082P03LogDown = N3.frac (1373396709253) (1099511627776) := by simp only [q11EdgeS005G034082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1373396709253 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (273885081477 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082P03LogDown - (1 : Rat)) = N3.frac (273885081477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1373396709253 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2472908337029 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082P03LogDown + (1 : Rat)) = N3.frac (2472908337029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (273885081477 : Int) * 1099511627776 * (2472908337029 : Int) = (273885081477 : Int) * 1099511627776 * (2472908337029 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082P03LogDown - (1 : Rat)) / (q11EdgeS005G034082P03LogDown + (1 : Rat))) = N3.frac (273885081477) (2472908337029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082P03LogDown = ((q11EdgeS005G034082P03LogDown - (1 : Rat)) / (q11EdgeS005G034082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082P03LogDown = N3.frac (273885081477) (2472908337029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (273885081477 : Int) * 2472908337029 = (273885081477 : Int) * 2472908337029 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082P03LogDown = q11EdgeS005G034082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082P03LogH0 : Rat := ((472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716 : Rat) / 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055)
def q11EdgeS005G034082P03LogH1 : Rat := ((77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327 : Rat) / 230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565)
def q11EdgeS005G034082P03LogH2 : Rat := ((2537848939336223593039779208235538816663899248823189218903157891356500157856 : Rat) / 12577977161750147476176850404922890666423821295370722830465169115712380572655)
def q11EdgeS005G034082P03LogH3 : Rat := ((415326597499207560752739899342264754597265040762695 : Rat) / 2879537906947209119037317816885022944427307229104637)
def q11EdgeS005G034082P03LogH4 : Rat := ((67943149417523843134529012 : Rat) / 605412288691405891002137259)
def q11EdgeS005G034082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P03LogP1 : Rat := ((75013037855662928501529 : Rat) / 6115275643347534252546841)
def q11EdgeS005G034082P03LogP2 : Rat := ((5626955848335119562586146078958729485355337841 : Rat) / 37396596194119598948536595024480817460094899079281)
def q11EdgeS005G034082P03LogP3 : Rat := ((422095052063306231882932261320541281619763835047607254520035680058889 : Rat) / 228690493850002681385033643725870739389524023552194960553912165740225101321)
def q11EdgeS005G034082P03LogP4 : Rat := ((31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281 : Rat) / 1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961)
def q11EdgeS005G034082P03LogP5 : Rat := ((2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649 : Rat) / 8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201)
def q11EdgeS005G034082P03LogP6 : Rat := ((178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321 : Rat) / 52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041)
theorem q11EdgeS005G034082P03LogH6_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 6 0 = q11EdgeS005G034082P03LogH6 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082P03LogH5_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 5 1 = q11EdgeS005G034082P03LogH5 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6115275643347534252546841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH6)) = q11EdgeS005G034082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 5 0 q11EdgeS005G034082P03LogH6 q11EdgeS005G034082P03LogH5 q11EdgeS005G034082P03LogH6_exact hBridge32
theorem q11EdgeS005G034082P03LogH4_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 4 2 = q11EdgeS005G034082P03LogH4 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH4 = N3.frac (67943149417523843134529012) (605412288691405891002137259) := by simp only [q11EdgeS005G034082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67268032076822876778015251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (1 : Int) * (67268032076822876778015251 : Int) = (75013037855662928501529 : Int) * 6115275643347534252546841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH5) = N3.frac (75013037855662928501529) (67268032076822876778015251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67268032076822876778015251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (605412288691405891002137259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67268032076822876778015251 + (75013037855662928501529 : Int) * 9) * (605412288691405891002137259 : Int) = (67943149417523843134529012 : Int) * 9 * 67268032076822876778015251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH5)) = N3.frac (67943149417523843134529012) (605412288691405891002137259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (605412288691405891002137259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (605412288691405891002137259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67943149417523843134529012 : Int) * 605412288691405891002137259 = (67943149417523843134529012 : Int) * 605412288691405891002137259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH5)) = q11EdgeS005G034082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 4 1 q11EdgeS005G034082P03LogH5 q11EdgeS005G034082P03LogH4 q11EdgeS005G034082P03LogH5_exact hBridge32
theorem q11EdgeS005G034082P03LogH3_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 3 3 = q11EdgeS005G034082P03LogH3 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH3 = N3.frac (415326597499207560752739899342264754597265040762695) (2879537906947209119037317816885022944427307229104637) := by simp only [q11EdgeS005G034082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH4 = N3.frac (67943149417523843134529012) (605412288691405891002137259) := by simp only [q11EdgeS005G034082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (605412288691405891002137259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (411362558135315588433902545269288992061043889872091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (67943149417523843134529012 : Int) * (411362558135315588433902545269288992061043889872091 : Int) = (566291337698853188405336296139394648031592984372 : Int) * 6115275643347534252546841 * 605412288691405891002137259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH4) = N3.frac (566291337698853188405336296139394648031592984372) (411362558135315588433902545269288992061043889872091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (411362558135315588433902545269288992061043889872091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2879537906947209119037317816885022944427307229104637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 411362558135315588433902545269288992061043889872091 + (566291337698853188405336296139394648031592984372 : Int) * 7) * (2879537906947209119037317816885022944427307229104637 : Int) = (415326597499207560752739899342264754597265040762695 : Int) * 7 * 411362558135315588433902545269288992061043889872091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH4)) = N3.frac (415326597499207560752739899342264754597265040762695) (2879537906947209119037317816885022944427307229104637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2879537906947209119037317816885022944427307229104637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2879537906947209119037317816885022944427307229104637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (415326597499207560752739899342264754597265040762695 : Int) * 2879537906947209119037317816885022944427307229104637 = (415326597499207560752739899342264754597265040762695 : Int) * 2879537906947209119037317816885022944427307229104637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH4)) = q11EdgeS005G034082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 3 2 q11EdgeS005G034082P03LogH4 q11EdgeS005G034082P03LogH3 q11EdgeS005G034082P03LogH4_exact hBridge32
theorem q11EdgeS005G034082P03LogH2_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 2 4 = q11EdgeS005G034082P03LogH2 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH2 = N3.frac (2537848939336223593039779208235538816663899248823189218903157891356500157856) (12577977161750147476176850404922890666423821295370722830465169115712380572655) := by simp only [q11EdgeS005G034082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH3 = N3.frac (415326597499207560752739899342264754597265040762695) (2879537906947209119037317816885022944427307229104637) := by simp only [q11EdgeS005G034082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2879537906947209119037317816885022944427307229104637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2515595432350029495235370080984578133284764259074144566093033823142476114531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (415326597499207560752739899342264754597265040762695 : Int) * (2515595432350029495235370080984578133284764259074144566093033823142476114531 : Int) = (4450701397238819560881825450192136675826997949808930562024813642804808665 : Int) * 6115275643347534252546841 * 2879537906947209119037317816885022944427307229104637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH3) = N3.frac (4450701397238819560881825450192136675826997949808930562024813642804808665) (2515595432350029495235370080984578133284764259074144566093033823142476114531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2515595432350029495235370080984578133284764259074144566093033823142476114531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12577977161750147476176850404922890666423821295370722830465169115712380572655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2515595432350029495235370080984578133284764259074144566093033823142476114531 + (4450701397238819560881825450192136675826997949808930562024813642804808665 : Int) * 5) * (12577977161750147476176850404922890666423821295370722830465169115712380572655 : Int) = (2537848939336223593039779208235538816663899248823189218903157891356500157856 : Int) * 5 * 2515595432350029495235370080984578133284764259074144566093033823142476114531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH3)) = N3.frac (2537848939336223593039779208235538816663899248823189218903157891356500157856) (12577977161750147476176850404922890666423821295370722830465169115712380572655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12577977161750147476176850404922890666423821295370722830465169115712380572655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12577977161750147476176850404922890666423821295370722830465169115712380572655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2537848939336223593039779208235538816663899248823189218903157891356500157856 : Int) * 12577977161750147476176850404922890666423821295370722830465169115712380572655 = (2537848939336223593039779208235538816663899248823189218903157891356500157856 : Int) * 12577977161750147476176850404922890666423821295370722830465169115712380572655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH3)) = q11EdgeS005G034082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 2 3 q11EdgeS005G034082P03LogH3 q11EdgeS005G034082P03LogH2 q11EdgeS005G034082P03LogH3_exact hBridge32
theorem q11EdgeS005G034082P03LogH1_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 1 5 = q11EdgeS005G034082P03LogH1 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH1 = N3.frac (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327) (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565) := by simp only [q11EdgeS005G034082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH2 = N3.frac (2537848939336223593039779208235538816663899248823189218903157891356500157856) (12577977161750147476176850404922890666423821295370722830465169115712380572655) := by simp only [q11EdgeS005G034082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12577977161750147476176850404922890666423821295370722830465169115712380572655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (2537848939336223593039779208235538816663899248823189218903157891356500157856 : Int) * (76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855 : Int) = (190371758558382151351898196998657958155335574967694869663263050028921422063448659669661330037361824 : Int) * 6115275643347534252546841 * 12577977161750147476176850404922890666423821295370722830465169115712380572655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH2) = N3.frac (190371758558382151351898196998657958155335574967694869663263050028921422063448659669661330037361824) (76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855 + (190371758558382151351898196998657958155335574967694869663263050028921422063448659669661330037361824 : Int) * 3) * (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 : Int) = (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327 : Int) * 3 * 76917797379832226004182290164811062506744431260277112684233871135758626313520520516027260983791232855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH2)) = N3.frac (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327) (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327 : Int) * 230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 = (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327 : Int) * 230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH2)) = q11EdgeS005G034082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 1 4 q11EdgeS005G034082P03LogH2 q11EdgeS005G034082P03LogH1 q11EdgeS005G034082P03LogH2_exact hBridge32
theorem q11EdgeS005G034082P03LogH0_exact : hsum (q11EdgeS005G034082P03LogY ^ 2) 0 6 = q11EdgeS005G034082P03LogH0 := by
  have hBridge1 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge8 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082P03LogH0 = N3.frac (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716) (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055) := by simp only [q11EdgeS005G034082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082P03LogH1 = N3.frac (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327) (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565) := by simp only [q11EdgeS005G034082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (75013037855662928501529 : Int) * (77488912655507372458237984755807036381210437985180197293223660285845390579710866495036244973903318327 : Int) * (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) = (1937559579473910904397739141233072647834978899637574097005894751368140582390751885310994823726698551656819651037879597740661 : Int) * 6115275643347534252546841 * 230753392139496678012546870494433187520233293780831338052701613407275878940561561548081782951373698565 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH1) = N3.frac (1937559579473910904397739141233072647834978899637574097005894751368140582390751885310994823726698551656819651037879597740661) (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 + (1937559579473910904397739141233072647834978899637574097005894751368140582390751885310994823726698551656819651037879597740661 : Int) * 1) * (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) = (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716 : Int) * 1 * 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH1)) = N3.frac (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716) (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716 : Int) * 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 = (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716 : Int) * 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082P03LogY ^ 2) * q11EdgeS005G034082P03LogH1)) = q11EdgeS005G034082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 0 5 q11EdgeS005G034082P03LogH1 q11EdgeS005G034082P03LogH0 q11EdgeS005G034082P03LogH1_exact hBridge32
theorem q11EdgeS005G034082P03LogP0_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P03LogP0 := by
  have hBridge1 : q11EdgeS005G034082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082P03LogP1_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P03LogP1 := by
  have hBridge1 : q11EdgeS005G034082P03LogP1 = N3.frac (75013037855662928501529) (6115275643347534252546841) := by simp only [q11EdgeS005G034082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (75013037855662928501529 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 1 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP0 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75013037855662928501529 : Int) * 6115275643347534252546841 = (75013037855662928501529 : Int) * 6115275643347534252546841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP0 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 0 q11EdgeS005G034082P03LogP0 q11EdgeS005G034082P03LogP1 q11EdgeS005G034082P03LogP0_exact hBridge19
theorem q11EdgeS005G034082P03LogP2_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P03LogP2 := by
  have hBridge1 : q11EdgeS005G034082P03LogP2 = N3.frac (5626955848335119562586146078958729485355337841) (37396596194119598948536595024480817460094899079281) := by simp only [q11EdgeS005G034082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP1 = N3.frac (75013037855662928501529) (6115275643347534252546841) := by simp only [q11EdgeS005G034082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37396596194119598948536595024480817460094899079281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75013037855662928501529 : Int) * (75013037855662928501529 : Int) * (37396596194119598948536595024480817460094899079281 : Int) = (5626955848335119562586146078958729485355337841 : Int) * 6115275643347534252546841 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP1 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (5626955848335119562586146078958729485355337841) (37396596194119598948536595024480817460094899079281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37396596194119598948536595024480817460094899079281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37396596194119598948536595024480817460094899079281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5626955848335119562586146078958729485355337841 : Int) * 37396596194119598948536595024480817460094899079281 = (5626955848335119562586146078958729485355337841 : Int) * 37396596194119598948536595024480817460094899079281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP1 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 1 q11EdgeS005G034082P03LogP1 q11EdgeS005G034082P03LogP2 q11EdgeS005G034082P03LogP1_exact hBridge19
theorem q11EdgeS005G034082P03LogP3_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P03LogP3 := by
  have hBridge1 : q11EdgeS005G034082P03LogP3 = N3.frac (422095052063306231882932261320541281619763835047607254520035680058889) (228690493850002681385033643725870739389524023552194960553912165740225101321) := by simp only [q11EdgeS005G034082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP2 = N3.frac (5626955848335119562586146078958729485355337841) (37396596194119598948536595024480817460094899079281) := by simp only [q11EdgeS005G034082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (37396596194119598948536595024480817460094899079281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (228690493850002681385033643725870739389524023552194960553912165740225101321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5626955848335119562586146078958729485355337841 : Int) * (75013037855662928501529 : Int) * (228690493850002681385033643725870739389524023552194960553912165740225101321 : Int) = (422095052063306231882932261320541281619763835047607254520035680058889 : Int) * 37396596194119598948536595024480817460094899079281 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP2 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (422095052063306231882932261320541281619763835047607254520035680058889) (228690493850002681385033643725870739389524023552194960553912165740225101321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228690493850002681385033643725870739389524023552194960553912165740225101321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (228690493850002681385033643725870739389524023552194960553912165740225101321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (422095052063306231882932261320541281619763835047607254520035680058889 : Int) * 228690493850002681385033643725870739389524023552194960553912165740225101321 = (422095052063306231882932261320541281619763835047607254520035680058889 : Int) * 228690493850002681385033643725870739389524023552194960553912165740225101321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP2 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 2 q11EdgeS005G034082P03LogP2 q11EdgeS005G034082P03LogP3 q11EdgeS005G034082P03LogP2_exact hBridge19
theorem q11EdgeS005G034082P03LogP4_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P03LogP4 := by
  have hBridge1 : q11EdgeS005G034082P03LogP4 = N3.frac (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281) (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961) := by simp only [q11EdgeS005G034082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP3 = N3.frac (422095052063306231882932261320541281619763835047607254520035680058889) (228690493850002681385033643725870739389524023552194960553912165740225101321) := by simp only [q11EdgeS005G034082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (228690493850002681385033643725870739389524023552194960553912165740225101321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (422095052063306231882932261320541281619763835047607254520035680058889 : Int) * (75013037855662928501529 : Int) * (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 : Int) = (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281 : Int) * 228690493850002681385033643725870739389524023552194960553912165740225101321 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP3 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281) (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281 : Int) * 1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 = (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281 : Int) * 1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP3 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 3 q11EdgeS005G034082P03LogP3 q11EdgeS005G034082P03LogP4 q11EdgeS005G034082P03LogP3_exact hBridge19
theorem q11EdgeS005G034082P03LogP5_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P03LogP5 := by
  have hBridge1 : q11EdgeS005G034082P03LogP5 = N3.frac (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649) (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201) := by simp only [q11EdgeS005G034082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP4 = N3.frac (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281) (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961) := by simp only [q11EdgeS005G034082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31662632119112805069058938486786115135381398153157513939603032933823986151732148751246541281 : Int) * (75013037855662928501529 : Int) * (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 : Int) = (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649 : Int) * 1398505406906040472803314366632928409213535113823220230622434020650156842064009463927768381523476961 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP4 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649) (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649 : Int) * 8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 = (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649 : Int) * 8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP4 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 4 q11EdgeS005G034082P03LogP4 q11EdgeS005G034082P03LogP5 q11EdgeS005G034082P03LogP4_exact hBridge19
theorem q11EdgeS005G034082P03LogP6_exact : (q11EdgeS005G034082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P03LogP6 := by
  have hBridge1 : q11EdgeS005G034082P03LogP6 = N3.frac (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321) (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041) := by simp only [q11EdgeS005G034082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082P03LogP5 = N3.frac (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649) (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201) := by simp only [q11EdgeS005G034082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge10 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge9.trans hBridge8
  have hInt11 : (8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2375110221760937776925741479640750389391981775599453338176706131893638351138803019857153220148912390437257370118649 : Int) * (75013037855662928501529 : Int) * (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 : Int) = (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321 : Int) * 8552246051942341824178118781157651302343133832317864322431239954115301836323642175754719177714232858040697898601047836830201 * 6115275643347534252546841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082P03LogP5 * (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321) (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321 : Int) * 52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 = (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321 : Int) * 52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082P03LogP5 * (q11EdgeS005G034082P03LogY ^ 2)) = q11EdgeS005G034082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03LogY ^ 2) 5 q11EdgeS005G034082P03LogP5 q11EdgeS005G034082P03LogP6 q11EdgeS005G034082P03LogP5_exact hBridge19
def q11EdgeS005G034082P03LogPositive : QI := ⟨((-517569002843 : Rat) / 1099511627776), ((-64696125355 : Rat) / 137438953472)⟩
theorem q11EdgeS005G034082P03LogPositive_exact : logPos q11EdgeS005G034082P03LogArgument q11EdgeS005G034082P03LogK = q11EdgeS005G034082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082P03LogArgument q11EdgeS005G034082P03LogK q11EdgeS005G034082P03LogDown q11EdgeS005G034082P03LogUp q11EdgeS005G034082P03LogY q11EdgeS005G034082P03LogH0 q11EdgeS005G034082P03LogP6 q11EdgeS005G034082P03LogPositive
    q11EdgeS005G034082P03LogDown_exact q11EdgeS005G034082P03LogUp_exact q11EdgeS005G034082P03LogY_exact q11EdgeS005G034082P03LogH0_exact q11EdgeS005G034082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03LogDown = N3.frac (1373396709253) (1099511627776) := by simp only [q11EdgeS005G034082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P03LogUp = N3.frac (686698354627) (549755813888) := by simp only [q11EdgeS005G034082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P03LogY = N3.frac (273885081477) (2472908337029) := by simp only [q11EdgeS005G034082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082P03LogH0 = N3.frac (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716) (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055) := by simp only [q11EdgeS005G034082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P03LogP6 = N3.frac (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321) (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041) := by simp only [q11EdgeS005G034082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1373396709253 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2472908337029 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2472908337029 ≤ (273885081477 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G034082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (273885081477 : Int) * (472311092436302711234194272104903894276707339677120111830724092227709741580191071551820549598009505743895204074095510623401716 : Int) * (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) = (129358962034407646499013301443898311375230583710751956701473219631693145009797246361198308054333753077687237463183191272170298049561614532 : Int) * 2472908337029 * 470373532856828800329796532963670821628872360777482537733718197476341600997800319666509554774282807192238384423057631025661055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0) = N3.frac (129358962034407646499013301443898311375230583710751956701473219631693145009797246361198308054333753077687237463183191272170298049561614532) (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (129358962034407646499013301443898311375230583710751956701473219631693145009797246361198308054333753077687237463183191272170298049561614532 : Int) * (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) = (258717924068815292998026602887796622750461167421503913402946439263386290019594492722396616108667506155374474926366382544340596099123229064 : Int) * 1 * 1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) = N3.frac (258717924068815292998026602887796622750461167421503913402946439263386290019594492722396616108667506155374474926366382544340596099123229064) (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (129331478796939626848705858412633816546765964969069882967044378416003901601762145501718157426548531014626262381478190458325613858905503287702058880083579469223189 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (273885081477 : Int) * (178164232976325198481108380504358511031472201283396658309861196088137157152684048795261244212206116496813602648319635695923162322507914321 : Int) * (129331478796939626848705858412633816546765964969069882967044378416003901601762145501718157426548531014626262381478190458325613858905503287702058880083579469223189 : Int) = (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 2472908337029 * 52299341977358114237035091972258492523158357844906359984317564285221903976091739095629688514724462287135413937969696550917686788052140555684715945041 := by decide +kernel
  have hBridge31 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) = N3.frac (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117) (129331478796939626848705858412633816546765964969069882967044378416003901601762145501718157426548531014626262381478190458325613858905503287702058880083579469223189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2472908337029 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (273885081477 : Int) * (273885081477 : Int) * (6115275643347534252546841 : Int) = (75013037855662928501529 : Int) * 2472908337029 * 2472908337029 := by decide +kernel
  have hBridge36 : (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) = N3.frac (75013037855662928501529) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G034082P03LogY ^ 2) = (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogY) := pow_two q11EdgeS005G034082P03LogY
  have hBridge38 : (q11EdgeS005G034082P03LogY ^ 2) = N3.frac (75013037855662928501529) (6115275643347534252546841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6115275643347534252546841 - (75013037855662928501529 : Int) * 1) * (6115275643347534252546841 : Int) = (6040262605491871324045312 : Int) * 1 * 6115275643347534252546841 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2)) = N3.frac (6040262605491871324045312) (6115275643347534252546841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (129331478796939626848705858412633816546765964969069882967044378416003901601762145501718157426548531014626262381478190458325613858905503287702058880083579469223189 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6115275643347534252546841 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (127745034018203042969422843319180883460386170325933134637063961074918670714785864411695264288618719292502897865224077133970199435186007264715534687487525962907648 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6040262605491871324045312 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 6115275643347534252546841 * (127745034018203042969422843319180883460386170325933134637063961074918670714785864411695264288618719292502897865224077133970199435186007264715534687487525962907648 : Int) = (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 129331478796939626848705858412633816546765964969069882967044378416003901601762145501718157426548531014626262381478190458325613858905503287702058880083579469223189 * (6040262605491871324045312 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))) = N3.frac (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117) (127745034018203042969422843319180883460386170325933134637063961074918670714785864411695264288618719292502897865224077133970199435186007264715534687487525962907648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (127745034018203042969422843319180883460386170325933134637063961074918670714785864411695264288618719292502897865224077133970199435186007264715534687487525962907648 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * (63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 : Int) = (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 1 * 127745034018203042969422843319180883460386170325933134637063961074918670714785864411695264288618719292502897865224077133970199435186007264715534687487525962907648 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2)))) = N3.frac (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117) (63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G034082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G034082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G034082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G034082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((686698354627 : Int) * 1099511627776 - (1373396709253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1373396709253 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1373396709253 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1373396709253 : Int) = (1 : Int) * 1099511627776 * (1373396709253 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) / q11EdgeS005G034082P03LogDown) = N3.frac (1) (1373396709253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((258717924068815292998026602887796622750461167421503913402946439263386290019594492722396616108667506155374474926366382544340596099123229064 : Int) * 63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 - (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595) * (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) = (781362101058991385506465107990175631076252376689791004600835683062646052136187713410367436133939143414880679454183946768755179198006434509082508648091073138407549 : Int) * 1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 * 63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) = N3.frac (781362101058991385506465107990175631076252376689791004600835683062646052136187713410367436133939143414880679454183946768755179198006434509082508648091073138407549) (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G034082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((781362101058991385506465107990175631076252376689791004600835683062646052136187713410367436133939143414880679454183946768755179198006434509082508648091073138407549 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) * (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Int) = (-157704918703835628346234072151043741303044398994352346015565034075730189991122211347414865124071865090163310460390337677479061257417392395526247271610695043174522058828111852051 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogK : Rat) * L2.hi)) = N3.frac (-157704918703835628346234072151043741303044398994352346015565034075730189991122211347414865124071865090163310460390337677479061257417392395526247271610695043174522058828111852051) (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((258717924068815292998026602887796622750461167421503913402946439263386290019594492722396616108667506155374474926366382544340596099123229064 : Int) * 63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 + (48796525465008037198046565439703749147473167159763637728505862803160118959914024033528369562560466894647547372216926399716872909431576664784420132117 : Int) * 1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595) * (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) = (781362101064359003307615992081960753274619789096013052988409683212781697044535326495957978777627264066762330812595176979699041101975290529119982081217359352940419 : Int) * 1163190630919436200170110231089120992385624834702745667896175810142135333094201835593512746961810884189904063939765063943095755145459705595 * 63872517009101521484711421659590441730193085162966567318531980537459335357392932205847632144309359646251448932612038566985099717593003632357767343743762981453824 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) = N3.frac (781362101064359003307615992081960753274619789096013052988409683212781697044535326495957978777627264066762330812595176979699041101975290529119982081217359352940419) (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1373396709253 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((781362101064359003307615992081960753274619789096013052988409683212781697044535326495957978777627264066762330812595176979699041101975290529119982081217359352940419 : Int) * 1373396709253 + (1 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) * (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) = (781362101066916886555648035545891189411192090983338914715423416857591810185285035995987758423629084737717902580163807460594418440117470406673222738326511722153859 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 * 1373396709253 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) / q11EdgeS005G034082P03LogDown)) = N3.frac (781362101066916886555648035545891189411192090983338914715423416857591810185285035995987758423629084737717902580163807460594418440117470406673222738326511722153859) (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G034082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((781362101066916886555648035545891189411192090983338914715423416857591810185285035995987758423629084737717902580163807460594418440117470406673222738326511722153859 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320) * (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Int) = (-157704918703079793666373392906886318091317367049617259153978620360471694731683068975743132628349423169486235752031871007215478175847272726682511140447760379065674707381396786669 : Int) * 3512988435500583681659128191277474295160619683963161202519258929560263444656611271321619767937014780543829691293662121184180484467615199779677203905906963979960320 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) / q11EdgeS005G034082P03LogDown)) + ((q11EdgeS005G034082P03LogK : Rat) * L2.lo)) = N3.frac (-157704918703079793666373392906886318091317367049617259153978620360471694731683068975743132628349423169486235752031871007215478175847272726682511140447760379065674707381396786669) (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-517569002843 : Int) * 335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 ≤ (-157704918703835628346234072151043741303044398994352346015565034075730189991122211347414865124071865090163310460390337677479061257417392395526247271610695043174522058828111852051 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-157704918703835628346234072151043741303044398994352346015565034075730189991122211347414865124071865090163310460390337677479061257417392395526247271610695043174522058828111852051 : Int) * 1099511627776 < ((-517569002843 : Int)+1) * 335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogK : Rat) * L2.hi))) = N3.frac (-517569002843) 1099511627776 := root129_rdn_cert (-517569002843 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-517569002840 : Int)-1) * 335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 < (-157704918703079793666373392906886318091317367049617259153978620360471694731683068975743132628349423169486235752031871007215478175847272726682511140447760379065674707381396786669 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-157704918703079793666373392906886318091317367049617259153978620360471694731683068975743132628349423169486235752031871007215478175847272726682511140447760379065674707381396786669 : Int) * 1099511627776 ≤ (-517569002840 : Int) * 335024684476908081212914294364688329235136001964870567562032597499872536149655463344728447717381933264143914346090519064348267027627487161605568304625221632000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) / q11EdgeS005G034082P03LogDown)) + ((q11EdgeS005G034082P03LogK : Rat) * L2.lo))) = N3.frac (-517569002840) 1099511627776 := root129_rup_cert (-517569002840 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G034082P03LogPositive.lo = N3.frac (-517569002843) (1099511627776) := by simp only [q11EdgeS005G034082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G034082P03LogPositive.hi = N3.frac (-64696125355) (137438953472) := by simp only [q11EdgeS005G034082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-517569002843 : Int) * 1099511627776 = (-517569002843 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogK : Rat) * L2.hi))) = q11EdgeS005G034082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-517569002840 : Int) * 137438953472 = (-64696125355 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G034082P03LogY * q11EdgeS005G034082P03LogP6) / ((1 : Rat) - (q11EdgeS005G034082P03LogY ^ 2))))) + ((q11EdgeS005G034082P03LogUp - q11EdgeS005G034082P03LogDown) / q11EdgeS005G034082P03LogDown)) + ((q11EdgeS005G034082P03LogK : Rat) * L2.lo))) = q11EdgeS005G034082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G034082P03LogValue : QI := ⟨((-517569002843 : Rat) / 1099511627776), ((-64696125355 : Rat) / 137438953472)⟩
theorem q11EdgeS005G034082P03LogValue_exact : logI q11EdgeS005G034082P03LogArgument = q11EdgeS005G034082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082P03LogArgument q11EdgeS005G034082P03LogK q11EdgeS005G034082P03LogPositive q11EdgeS005G034082P03LogValue q11EdgeS005G034082P03LogK_exact q11EdgeS005G034082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03LogArgument = N3.frac (2974780766091738760745615740389735686870316721) (4763089965724347639331168935730117662751562500) := by simp only [q11EdgeS005G034082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4763089965724347639331168935730117662751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4763089965724347639331168935730117662751562500 < (2974780766091738760745615740389735686870316721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P03LogPositive.lo = N3.frac (-517569002843) (1099511627776) := by simp only [q11EdgeS005G034082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082P03LogPositive.hi = N3.frac (-64696125355) (137438953472) := by simp only [q11EdgeS005G034082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082P03LogValue.lo = N3.frac (-517569002843) (1099511627776) := by simp only [q11EdgeS005G034082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082P03LogValue.hi = N3.frac (-64696125355) (137438953472) := by simp only [q11EdgeS005G034082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-517569002843 : Int) * 1099511627776 = (-517569002843 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082P03LogPositive.lo = q11EdgeS005G034082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-64696125355 : Int) * 137438953472 = (-64696125355 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082P03LogPositive.hi = q11EdgeS005G034082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082P03AtanMagnitude : Rat := ((50304788867156837989689 : Rat) / 21076265872362500000000)
def q11EdgeS005G034082P03AtanReduced : Rat := ((21076265872362500000000 : Rat) / 50304788867156837989689)
def q11EdgeS005G034082P03AtanRatio : Rat := ((-8152257122431837989689 : Rat) / 121685843606676175979378)
def q11EdgeS005G034082P03AtanDown : Rat := ((-18415251177 : Rat) / 274877906944)
def q11EdgeS005G034082P03AtanUp : Rat := ((-73661004707 : Rat) / 1099511627776)
def q11EdgeS005G034082P03AtanIndex : Nat := 2
theorem q11EdgeS005G034082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082P03AtanArgument = q11EdgeS005G034082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082P03AtanArgument = N3.frac (-50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (21076265872362500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-50304788867156837989689 : Int) * 1 < (0 : Int) * 21076265872362500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G034082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G034082P03AtanArgument) = N3.frac (50304788867156837989689) (21076265872362500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-50304788867156837989689) (21076265872362500000000))
  have hBridge8 : q11EdgeS005G034082P03AtanMagnitude = N3.frac (50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50304788867156837989689 : Int) * 21076265872362500000000 = (50304788867156837989689 : Int) * 21076265872362500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G034082P03AtanArgument) = q11EdgeS005G034082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G034082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082P03AtanMagnitude = q11EdgeS005G034082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G034082P03AtanMagnitude = N3.frac (50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (21076265872362500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 21076265872362500000000 < (50304788867156837989689 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (21076265872362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 21076265872362500000000 * (50304788867156837989689 : Int) = (21076265872362500000000 : Int) * 1 * (50304788867156837989689 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082P03AtanMagnitude) = N3.frac (21076265872362500000000) (50304788867156837989689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082P03AtanReduced = N3.frac (21076265872362500000000) (50304788867156837989689) := by simp only [q11EdgeS005G034082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (21076265872362500000000 : Int) * 50304788867156837989689 = (21076265872362500000000 : Int) * 50304788867156837989689 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082P03AtanMagnitude) = q11EdgeS005G034082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082P03AtanIndex_exact : atIdx q11EdgeS005G034082P03AtanReduced = q11EdgeS005G034082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G034082P03AtanReduced = N3.frac (21076265872362500000000) (50304788867156837989689) := by simp only [q11EdgeS005G034082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (50304788867156837989689 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 50304788867156837989689 ≤ (21076265872362500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (50304788867156837989689 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 50304788867156837989689 ≤ (21076265872362500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (50304788867156837989689 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (21076265872362500000000 : Int) * 8 < (5 : Int) * 50304788867156837989689 := by decide +kernel
  have hBridge37 : q11EdgeS005G034082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G034082P03AtanIndex]
theorem q11EdgeS005G034082P03AtanRatio_exact : (q11EdgeS005G034082P03AtanReduced - (q11EdgeS005G034082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082P03AtanReduced * ((q11EdgeS005G034082P03AtanIndex : Rat) / 4)) = q11EdgeS005G034082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G034082P03AtanReduced = N3.frac (21076265872362500000000) (50304788867156837989689) := by simp only [q11EdgeS005G034082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G034082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G034082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G034082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (100609577734313675979378 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((21076265872362500000000 : Int) * 2 - (1 : Int) * 50304788867156837989689) * (100609577734313675979378 : Int) = (-8152257122431837989689 : Int) * 50304788867156837989689 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082P03AtanReduced - ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8152257122431837989689) (100609577734313675979378) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21076265872362500000000 : Int) * (1 : Int) * (50304788867156837989689 : Int) = (10538132936181250000000 : Int) * 50304788867156837989689 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082P03AtanReduced * ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (10538132936181250000000) (50304788867156837989689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 50304788867156837989689 + (10538132936181250000000 : Int) * 1) * (50304788867156837989689 : Int) = (60842921803338087989689 : Int) * 1 * 50304788867156837989689 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082P03AtanReduced * ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (60842921803338087989689) (50304788867156837989689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (100609577734313675979378 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (50304788867156837989689 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121685843606676175979378 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60842921803338087989689 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-8152257122431837989689 : Int) * 50304788867156837989689 * (121685843606676175979378 : Int) = (-8152257122431837989689 : Int) * 100609577734313675979378 * (60842921803338087989689 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082P03AtanReduced - ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P03AtanReduced * ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8152257122431837989689) (121685843606676175979378) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082P03AtanRatio = N3.frac (-8152257122431837989689) (121685843606676175979378) := by simp only [q11EdgeS005G034082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (121685843606676175979378 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (121685843606676175979378 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-8152257122431837989689 : Int) * 121685843606676175979378 = (-8152257122431837989689 : Int) * 121685843606676175979378 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082P03AtanReduced - ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082P03AtanReduced * ((q11EdgeS005G034082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082P03AtanDown_exact : rdn q11EdgeS005G034082P03AtanRatio = q11EdgeS005G034082P03AtanDown := by
  have hBridge1 : q11EdgeS005G034082P03AtanRatio = N3.frac (-8152257122431837989689) (121685843606676175979378) := by simp only [q11EdgeS005G034082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (121685843606676175979378 : Nat) := by decide +kernel
  have hInt3 : (-73661004708 : Int) * 121685843606676175979378 ≤ (-8152257122431837989689 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8152257122431837989689 : Int) * 1099511627776 < ((-73661004708 : Int)+1) * 121685843606676175979378 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082P03AtanRatio) = N3.frac (-73661004708) 1099511627776 := root129_rdn_cert (-73661004708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73661004708 : Int) * 274877906944 = (-18415251177 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082P03AtanRatio) = q11EdgeS005G034082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082P03AtanUp_exact : rup q11EdgeS005G034082P03AtanRatio = q11EdgeS005G034082P03AtanUp := by
  have hBridge1 : q11EdgeS005G034082P03AtanRatio = N3.frac (-8152257122431837989689) (121685843606676175979378) := by simp only [q11EdgeS005G034082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (121685843606676175979378 : Nat) := by decide +kernel
  have hInt3 : ((-73661004707 : Int)-1) * 121685843606676175979378 < (-8152257122431837989689 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8152257122431837989689 : Int) * 1099511627776 ≤ (-73661004707 : Int) * 121685843606676175979378 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082P03AtanRatio) = N3.frac (-73661004707) 1099511627776 := root129_rup_cert (-73661004707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082P03AtanUp = N3.frac (-73661004707) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73661004707 : Int) * 1099511627776 = (-73661004707 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082P03AtanRatio) = q11EdgeS005G034082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082P03AtanH0 : Rat := ((946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G034082P03AtanH1 : Rat := ((12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G034082P03AtanH2 : Rat := ((33108542366859226702595302104250189346137522161436747092612045573181517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G034082P03AtanH3 : Rat := ((62580481985102572736347646428900421193472731111 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G034082P03AtanH4 : Rat := ((828084407701849558642535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G034082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082P03AtanP1 : Rat := ((339121475911999885329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082P03AtanP2 : Rat := ((115003375424733118456946471390109149438241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082P03AtanP3 : Rat := ((39000114408897311812273952077022870499762432837944516767466289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082P03AtanP4 : Rat := ((13225776359082109374045494722569510921591922645085936164292863270449848325873174081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082P03AtanP5 : Rat := ((4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082P03AtanP6 : Rat := ((1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082P03AtanH6_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 6 0 = q11EdgeS005G034082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082P03AtanH5_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 5 1 = q11EdgeS005G034082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-339121475911999885329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH6)) = q11EdgeS005G034082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 5 0 q11EdgeS005G034082P03AtanH6 q11EdgeS005G034082P03AtanH5 q11EdgeS005G034082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18be48d0995ef956 : q11EdgeS005G034082P03AtanH4 = N3.frac (828084407701849558642535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanH4_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 4 2 = q11EdgeS005G034082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH4 = N3.frac (828084407701849558642535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_18be48d0995ef956
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-339121475911999885329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-339121475911999885329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH5) = N3.frac (-339121475911999885329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-339121475911999885329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828084407701849558642535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH5)) = N3.frac (828084407701849558642535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828084407701849558642535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828084407701849558642535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH5)) = q11EdgeS005G034082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 4 1 q11EdgeS005G034082P03AtanH5 q11EdgeS005G034082P03AtanH4 q11EdgeS005G034082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf0cde89ba58a8e1 : q11EdgeS005G034082P03AtanH3 = N3.frac (62580481985102572736347646428900421193472731111) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanH3_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 3 3 = q11EdgeS005G034082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH3 = N3.frac (62580481985102572736347646428900421193472731111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cf0cde89ba58a8e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH4 = N3.frac (828084407701849558642535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_18be48d0995ef956
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-339121475911999885329 : Int) * (828084407701849558642535 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-31202356279951718602419460982480686766874335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH4) = N3.frac (-31202356279951718602419460982480686766874335) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-31202356279951718602419460982480686766874335 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62580481985102572736347646428900421193472731111 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH4)) = N3.frac (62580481985102572736347646428900421193472731111) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62580481985102572736347646428900421193472731111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62580481985102572736347646428900421193472731111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH4)) = q11EdgeS005G034082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 3 2 q11EdgeS005G034082P03AtanH4 q11EdgeS005G034082P03AtanH3 q11EdgeS005G034082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b05015bf3a6c6d7c : q11EdgeS005G034082P03AtanH2 = N3.frac (33108542366859226702595302104250189346137522161436747092612045573181517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanH2_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 2 4 = q11EdgeS005G034082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH2 = N3.frac (33108542366859226702595302104250189346137522161436747092612045573181517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b05015bf3a6c6d7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH3 = N3.frac (62580481985102572736347646428900421193472731111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cf0cde89ba58a8e1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-339121475911999885329 : Int) * (62580481985102572736347646428900421193472731111 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-21222385414072304886892096591599128756687953426647640821520450770519 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH3) = N3.frac (-21222385414072304886892096591599128756687953426647640821520450770519) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-21222385414072304886892096591599128756687953426647640821520450770519 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33108542366859226702595302104250189346137522161436747092612045573181517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH3)) = N3.frac (33108542366859226702595302104250189346137522161436747092612045573181517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33108542366859226702595302104250189346137522161436747092612045573181517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33108542366859226702595302104250189346137522161436747092612045573181517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH3)) = q11EdgeS005G034082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 2 3 q11EdgeS005G034082P03AtanH3 q11EdgeS005G034082P03AtanH2 q11EdgeS005G034082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd1b4867b8f9ed4b : q11EdgeS005G034082P03AtanH1 = N3.frac (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanH1_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 1 5 = q11EdgeS005G034082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH1 = N3.frac (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fd1b4867b8f9ed4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH2 = N3.frac (33108542366859226702595302104250189346137522161436747092612045573181517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b05015bf3a6c6d7c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-339121475911999885329 : Int) * (33108542366859226702595302104250189346137522161436747092612045573181517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-11227817752744278918729458180316458285861727155435575493543068071893496193603240581702264093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH2) = N3.frac (-11227817752744278918729458180316458285861727155435575493543068071893496193603240581702264093) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-11227817752744278918729458180316458285861727155435575493543068071893496193603240581702264093 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH2)) = N3.frac (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH2)) = q11EdgeS005G034082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 1 4 q11EdgeS005G034082P03AtanH2 q11EdgeS005G034082P03AtanH1 q11EdgeS005G034082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5d75545a319d62f : q11EdgeS005G034082P03AtanH0 = N3.frac (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanH0_exact : hsum (-q11EdgeS005G034082P03AtanDown ^ 2) 0 6 = q11EdgeS005G034082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge8 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (-339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082P03AtanH0 = N3.frac (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5d75545a319d62f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082P03AtanH1 = N3.frac (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fd1b4867b8f9ed4b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-339121475911999885329 : Int) * (12514458160962201454657437066060820097219460123515860577437995963807308317961344388344621043881 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1414640507261491194767557209504399116101069614064742363102959311742195018722216707397098216647312160209477425707283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH1) = N3.frac (-1414640507261491194767557209504399116101069614064742363102959311742195018722216707397098216647312160209477425707283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1414640507261491194767557209504399116101069614064742363102959311742195018722216707397098216647312160209477425707283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH1)) = N3.frac (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082P03AtanDown ^ 2)) * q11EdgeS005G034082P03AtanH1)) = q11EdgeS005G034082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082P03AtanDown ^ 2) 0 5 q11EdgeS005G034082P03AtanH1 q11EdgeS005G034082P03AtanH0 q11EdgeS005G034082P03AtanH1_exact hBridge33
theorem q11EdgeS005G034082P03AtanP0_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15cd9a80536753b0 : q11EdgeS005G034082P03AtanP1 = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP1_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP1 = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15cd9a80536753b0
  have hBridge2 : q11EdgeS005G034082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP0 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339121475911999885329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (339121475911999885329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP0 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 0 q11EdgeS005G034082P03AtanP0 q11EdgeS005G034082P03AtanP1 q11EdgeS005G034082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48dd6ebcbc72943d : q11EdgeS005G034082P03AtanP2 = N3.frac (115003375424733118456946471390109149438241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP2_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP2 = N3.frac (115003375424733118456946471390109149438241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48dd6ebcbc72943d
  have hBridge2 : q11EdgeS005G034082P03AtanP1 = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_15cd9a80536753b0
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339121475911999885329 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (115003375424733118456946471390109149438241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP1 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (115003375424733118456946471390109149438241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115003375424733118456946471390109149438241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (115003375424733118456946471390109149438241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP1 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 1 q11EdgeS005G034082P03AtanP1 q11EdgeS005G034082P03AtanP2 q11EdgeS005G034082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbaf6a07f0f51520 : q11EdgeS005G034082P03AtanP3 = N3.frac (39000114408897311812273952077022870499762432837944516767466289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP3_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP3 = N3.frac (39000114408897311812273952077022870499762432837944516767466289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cbaf6a07f0f51520
  have hBridge2 : q11EdgeS005G034082P03AtanP2 = N3.frac (115003375424733118456946471390109149438241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_48dd6ebcbc72943d
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115003375424733118456946471390109149438241 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (39000114408897311812273952077022870499762432837944516767466289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP2 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (39000114408897311812273952077022870499762432837944516767466289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39000114408897311812273952077022870499762432837944516767466289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (39000114408897311812273952077022870499762432837944516767466289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP2 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 2 q11EdgeS005G034082P03AtanP2 q11EdgeS005G034082P03AtanP3 q11EdgeS005G034082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f65800bacc9d037 : q11EdgeS005G034082P03AtanP4 = N3.frac (13225776359082109374045494722569510921591922645085936164292863270449848325873174081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP4_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP4 = N3.frac (13225776359082109374045494722569510921591922645085936164292863270449848325873174081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9f65800bacc9d037
  have hBridge2 : q11EdgeS005G034082P03AtanP3 = N3.frac (39000114408897311812273952077022870499762432837944516767466289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cbaf6a07f0f51520
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39000114408897311812273952077022870499762432837944516767466289 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (13225776359082109374045494722569510921591922645085936164292863270449848325873174081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP3 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (13225776359082109374045494722569510921591922645085936164292863270449848325873174081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13225776359082109374045494722569510921591922645085936164292863270449848325873174081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (13225776359082109374045494722569510921591922645085936164292863270449848325873174081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP3 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 3 q11EdgeS005G034082P03AtanP3 q11EdgeS005G034082P03AtanP4 q11EdgeS005G034082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7d2d95fdd249992 : q11EdgeS005G034082P03AtanP5 = N3.frac (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP5_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP5 = N3.frac (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d7d2d95fdd249992
  have hBridge2 : q11EdgeS005G034082P03AtanP4 = N3.frac (13225776359082109374045494722569510921591922645085936164292863270449848325873174081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9f65800bacc9d037
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13225776359082109374045494722569510921591922645085936164292863270449848325873174081 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP4 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP4 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 4 q11EdgeS005G034082P03AtanP4 q11EdgeS005G034082P03AtanP5 q11EdgeS005G034082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3af8b66e7f5bc1f4 : q11EdgeS005G034082P03AtanP6 = N3.frac (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanP6_exact : (q11EdgeS005G034082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G034082P03AtanP6 = N3.frac (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3af8b66e7f5bc1f4
  have hBridge2 : q11EdgeS005G034082P03AtanP5 = N3.frac (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d7d2d95fdd249992
  have hBridge3 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18415251177 : Int) * (-18415251177 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (339121475911999885329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082P03AtanDown ^ 2) = (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanDown) := pow_two q11EdgeS005G034082P03AtanDown
  have hBridge10 : (q11EdgeS005G034082P03AtanDown ^ 2) = N3.frac (339121475911999885329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4485144798973961099907517764247415489571330784210890736241850271433981884819729044722266860669254957649 : Int) * (339121475911999885329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082P03AtanP5 * (q11EdgeS005G034082P03AtanDown ^ 2)) = N3.frac (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082P03AtanP5 * (q11EdgeS005G034082P03AtanDown ^ 2)) = q11EdgeS005G034082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082P03AtanDown ^ 2) 5 q11EdgeS005G034082P03AtanP5 q11EdgeS005G034082P03AtanP6 q11EdgeS005G034082P03AtanP5_exact hBridge19
def q11EdgeS005G034082P03AtanSeries : QI := ⟨((-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017 : Rat) / (5005 * 2 ^ 494)), ((-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G034082P03AtanShifted : QI := ⟨((9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263 : Rat) / (477313995361328125 * 2 ^ 494)), ((1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G034082P03AtanPositive : QI := ⟨((5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Rat) / (95462799072265625 * 2 ^ 494)), ((28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G034082P03AtanValue : QI := ⟨((-1290873986779 : Rat) / 1099511627776), ((-1290873986777 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a332779d3123a77a : q11EdgeS005G034082P03AtanSeries.lo = N3.frac (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f573d03a3beac421 : q11EdgeS005G034082P03AtanSeries.hi = N3.frac (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanSeries_exact : atser q11EdgeS005G034082P03AtanRatio = q11EdgeS005G034082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082P03AtanRatio q11EdgeS005G034082P03AtanDown q11EdgeS005G034082P03AtanUp q11EdgeS005G034082P03AtanH0 q11EdgeS005G034082P03AtanP6 q11EdgeS005G034082P03AtanSeries
    q11EdgeS005G034082P03AtanDown_exact q11EdgeS005G034082P03AtanUp_exact q11EdgeS005G034082P03AtanH0_exact q11EdgeS005G034082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03AtanDown = N3.frac (-18415251177) (274877906944) := by simp only [q11EdgeS005G034082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082P03AtanUp = N3.frac (-73661004707) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082P03AtanH0 = N3.frac (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5d75545a319d62f
  have hBridge7 : q11EdgeS005G034082P03AtanP6 = N3.frac (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3af8b66e7f5bc1f4
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-18415251177 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-18415251177 : Int) * (946696133593480664850696845200201308068630156581510068084402850727920485107929413629758683541520970446700008591050477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-17433647088418694052918537607843193939047781087765347577728649732209493020146208106378333439313964579388774548972252408240661429 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) = N3.frac (-17433647088418694052918537607843193939047781087765347577728649732209493020146208106378333439313964579388774548972252408240661429) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G034082P03AtanDown) = N3.frac (18415251177) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18415251177) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18415251177 : Int) * (1521008923907079717141473067772848719259950195728176048104432215983358133861925626096012277757335317972288753846752751431521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) = N3.frac (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat)) = N3.frac (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-17433647088418694052918537607843193939047781087765347577728649732209493020146208106378333439313964579388774548972252408240661429 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) - (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat))) = N3.frac (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-17433647088418694052918537607843193939047781087765347577728649732209493020146208106378333439313964579388774548972252408240661429 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (28009761376207353199722338986817753145994740410844674341918353984304254087013349441451052012977220134672859727660276883427305530150217 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17124238702381484352730012171967221137627269159541781903138699372863500468535530462464317679808141344594015972861605798397201132381614351393741556335927 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) + (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat))) = N3.frac (-17124238702381484352730012171967221137627269159541781903138699372863500468535530462464317679808141344594015972861605798397201132381614351393741556335927) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-73661004707 : Int) * 274877906944 - (-18415251177 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G034082P03AtanUp - q11EdgeS005G034082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-17124238702381484352730012171967221137627269159541781903138699372863500468535530462464317679808141344594015972861605798397201132381614351393741556335927 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) + (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P03AtanUp - q11EdgeS005G034082P03AtanDown)) = N3.frac (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G034082P03AtanSeries.lo = N3.frac (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a332779d3123a77a
  have hBridge53 : q11EdgeS005G034082P03AtanSeries.hi = N3.frac (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f573d03a3beac421
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) - (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat))) = q11EdgeS005G034082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G034082P03AtanDown * q11EdgeS005G034082P03AtanH0) + (((-q11EdgeS005G034082P03AtanDown) * q11EdgeS005G034082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G034082P03AtanUp - q11EdgeS005G034082P03AtanDown)) = q11EdgeS005G034082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c333f9ad268f798f : q11EdgeS005G034082P03AtanShifted.lo = N3.frac (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80280157fab1bd79 : q11EdgeS005G034082P03AtanShifted.hi = N3.frac (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanShifted_exact : atanS q11EdgeS005G034082P03AtanReduced = q11EdgeS005G034082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082P03AtanReduced q11EdgeS005G034082P03AtanRatio q11EdgeS005G034082P03AtanIndex q11EdgeS005G034082P03AtanSeries q11EdgeS005G034082P03AtanShifted
    q11EdgeS005G034082P03AtanIndex_exact q11EdgeS005G034082P03AtanRatio_exact q11EdgeS005G034082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082P03AtanSeries.lo = N3.frac (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a332779d3123a77a
  have hBridge9 : q11EdgeS005G034082P03AtanSeries.hi = N3.frac (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f573d03a3beac421
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17124238702381505920246271851629184923828289009211704319088815723262743745668098376739964680087211261904065965321109496499191430794814590418999772003017 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G034082P03AtanSeries.lo) = N3.frac (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-17124238702148663372563643372786461735484583547097623502483337651794133527933988085695834057008295827229383227541182347476281950265944547800063709726007 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G034082P03AtanSeries.hi) = N3.frac (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G034082P03AtanShifted.lo = N3.frac (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c333f9ad268f798f
  have hBridge21 : q11EdgeS005G034082P03AtanShifted.hi = N3.frac (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80280157fab1bd79
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G034082P03AtanSeries.lo) = q11EdgeS005G034082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G034082P03AtanSeries.hi) = q11EdgeS005G034082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G034082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b7567e9b399e6b59 : q11EdgeS005G034082P03AtanPositive.lo = N3.frac (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d36dd9b6cf48fad1 : q11EdgeS005G034082P03AtanPositive.hi = N3.frac (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082P03AtanPositive_exact : atanP q11EdgeS005G034082P03AtanMagnitude = q11EdgeS005G034082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082P03AtanMagnitude q11EdgeS005G034082P03AtanReduced q11EdgeS005G034082P03AtanShifted q11EdgeS005G034082P03AtanPositive
    q11EdgeS005G034082P03AtanReduced_exact q11EdgeS005G034082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03AtanMagnitude = N3.frac (50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (21076265872362500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 21076265872362500000000 < (50304788867156837989689 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082P03AtanShifted.lo = N3.frac (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c333f9ad268f798f
  have hBridge24 : q11EdgeS005G034082P03AtanShifted.hi = N3.frac (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_80280157fab1bd79
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) - (1937191446152203205028544085043128558526289885917902387945976763843935220975350507215975153607378065755905261249096510638572566068951813806655674226729482025628785381 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P03AtanShifted.hi) = N3.frac (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (9685957230738810429369155337541897526859385155028221040781579627966436304533318124905600027759039724772326211143281914177417129151089450541430497870972607001940048263 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P03AtanShifted.lo) = N3.frac (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082P03AtanPositive.lo = N3.frac (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7567e9b399e6b59
  have hBridge46 : q11EdgeS005G034082P03AtanPositive.hi = N3.frac (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36dd9b6cf48fad1
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082P03AtanShifted.hi) = q11EdgeS005G034082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082P03AtanShifted.lo) = q11EdgeS005G034082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082P03AtanValue_exact : atanI q11EdgeS005G034082P03AtanArgument = q11EdgeS005G034082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082P03AtanArgument q11EdgeS005G034082P03AtanMagnitude q11EdgeS005G034082P03AtanPositive q11EdgeS005G034082P03AtanValue
    q11EdgeS005G034082P03AtanMagnitude_exact q11EdgeS005G034082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03AtanArgument = N3.frac (-50304788867156837989689) (21076265872362500000000) := by simp only [q11EdgeS005G034082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (21076265872362500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-50304788867156837989689 : Int) * 1 < (0 : Int) * 21076265872362500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G034082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082P03AtanPositive.lo = N3.frac (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b7567e9b399e6b59
  have hBridge10 : q11EdgeS005G034082P03AtanPositive.hi = N3.frac (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d36dd9b6cf48fad1
  have hBridge11 : (-q11EdgeS005G034082P03AtanPositive.hi) = N3.frac (-28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1290873986779 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 795295471682774955394516689474505137492741004070516839173278673166223260253466532793650961504030906891601636593489223018866904970148210961489320417089618899755859968 rfl
  have hInt14 : (-28661970794024218937439798159324426871719160757871230347129762700083008319430115846841412774751439755502581663673147818048683204385567027019846102952114634761149236857 : Int) * 1099511627776 < ((-1290873986779 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23617753738210258041581880396642365737931842908489140364029972237654066665985481793303430360109683648819232410691886007593191092334285957722858071582910381100244140031 rfl
  have hBridge15 : (rdn (-q11EdgeS005G034082P03AtanPositive.hi)) = N3.frac (-1290873986779) 1099511627776 := root129_rdn_cert (-1290873986779 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G034082P03AtanPositive.lo) = N3.frac (-5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1290873986777 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (-5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159511430146062959197465391501950480938044282016715859950559956527519330037875791699939801635688613158820116821081963689384546288071145286409580522730122152167604223 rfl
  have hInt19 : (-5732394158800402668308833565120243288192442899575871018760867117853394046614133036222607116968478881972979232392575721250936666591094106474987587940583532158304724251 : Int) * 1099511627776 ≤ (-1290873986777 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4723098411832543640197814025721423694146872500495215580690090225636538655209913873519476462687054297983346692635993082433027053172815688450459897877269877847832395776 rfl
  have hBridge20 : (rup (-q11EdgeS005G034082P03AtanPositive.lo)) = N3.frac (-1290873986777) 1099511627776 := root129_rup_cert (-1290873986777 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G034082P03AtanValue.lo = N3.frac (-1290873986779) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G034082P03AtanValue.hi = N3.frac (-1290873986777) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1290873986779 : Int) * 1099511627776 = (-1290873986779 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G034082P03AtanPositive.hi)) = q11EdgeS005G034082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1290873986777 : Int) * 1099511627776 = (-1290873986777 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G034082P03AtanPositive.lo)) = q11EdgeS005G034082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G034082P03 : EV := ⟨⟨((297920100193 : Rat) / 549755813888), ((148960050097 : Rat) / 274877906944)⟩, ⟨((-517569002843 : Rat) / 2199023255552), ((-64696125355 : Rat) / 274877906944)⟩, ⟨((-1290873986779 : Rat) / 1099511627776), ((-1290873986777 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082P03AtU_exact : edge q11EdgeS005G034082P03U q11EdgeS005G034082Y = q11EdgeS005G034082P03 := by
  refine q11Edge082_exact q11EdgeS005G034082P03U q11EdgeS005G034082Y q11EdgeS005G034082P03LogArgument q11EdgeS005G034082P03AtanArgument q11EdgeS005G034082P03LogValue q11EdgeS005G034082P03AtanValue q11EdgeS005G034082P03
    q11EdgeS005G034082P03LogArgument_exact q11EdgeS005G034082P03AtanArgument_exact q11EdgeS005G034082P03LogValue_exact q11EdgeS005G034082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082P03U = N3.frac (-50304788867156837989689) (69015143017488181101250) := by simp only [q11EdgeS005G034082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (69015143017488181101250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-50304788867156837989689 : Int) * 1 < (0 : Int) * 69015143017488181101250 := by decide +kernel
  have hBridge19 : q11EdgeS005G034082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082P03LogValue.lo = N3.frac (-517569002843) (1099511627776) := by simp only [q11EdgeS005G034082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082P03LogValue.hi = N3.frac (-64696125355) (137438953472) := by simp only [q11EdgeS005G034082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-517569002843 : Int) * (2199023255552 : Int) = (-517569002843 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) = N3.frac (-517569002843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-64696125355 : Int) * (274877906944 : Int) = (-64696125355 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) = N3.frac (-64696125355) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082P03AtanValue.lo = N3.frac (-1290873986779) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082P03AtanValue.hi = N3.frac (-1290873986777) (1099511627776) := by simp only [q11EdgeS005G034082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-64696125355 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-339574032299 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) - (1 : Rat)) = N3.frac (-339574032299) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18970738060087967609369216942080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-50304788867156837989689 : Int) * (-339574032299 : Int) * (18970738060087967609369216942080000 : Int) = (17082199999570291723809362714965011 : Int) * 69015143017488181101250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) - (1 : Rat))) = N3.frac (17082199999570291723809362714965011) (18970738060087967609369216942080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (-1290873986779 : Int) * (36482188577092245402633109504 : Int) = (-13080193919745557080045859375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.lo) = N3.frac (-13080193919745557080045859375) (36482188577092245402633109504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18970738060087967609369216942080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18970738060087967609369216942080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17082199999570291723809362714965011 : Int) * 36482188577092245402633109504 + (-13080193919745557080045859375 : Int) * 18970738060087967609369216942080000) * (18970738060087967609369216942080000 : Int) = (10280499161302602042185515839965011 : Int) * 18970738060087967609369216942080000 * 36482188577092245402633109504 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.lo)) = N3.frac (10280499161302602042185515839965011) (18970738060087967609369216942080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-517569002843 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2716592258395 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2716592258395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (69015143017488181101250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (30353180896140748174990747107328000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-50304788867156837989689 : Int) * (-2716592258395 : Int) * (30353180896140748174990747107328000 : Int) = (27331519999342649631415274446737831 : Int) * 69015143017488181101250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) - (1 : Rat))) = N3.frac (27331519999342649631415274446737831) (30353180896140748174990747107328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (-1290873986777 : Int) * (474268451502199190234230423552 : Int) = (-170042520956428788717191640625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.hi) = N3.frac (-170042520956428788717191640625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (30353180896140748174990747107328000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2334860068933903705768519008256000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((27331519999342649631415274446737831 : Int) * 474268451502199190234230423552 + (-170042520956428788717191640625 : Int) * 30353180896140748174990747107328000) * (2334860068933903705768519008256000 : Int) = (1265292204471631319501154572825987 : Int) * 30353180896140748174990747107328000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.hi)) = N3.frac (1265292204471631319501154572825987) (2334860068933903705768519008256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18970738060087967609369216942080000 : Nat) := by decide +kernel
  have hInt79 : (595840200386 : Int) * 18970738060087967609369216942080000 ≤ (10280499161302602042185515839965011 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10280499161302602042185515839965011 : Int) * 1099511627776 < ((595840200386 : Int)+1) * 18970738060087967609369216942080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.lo))) = N3.frac (595840200386) 1099511627776 := root129_rdn_cert (595840200386 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2334860068933903705768519008256000 : Nat) := by decide +kernel
  have hInt83 : ((595840200388 : Int)-1) * 2334860068933903705768519008256000 < (1265292204471631319501154572825987 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1265292204471631319501154572825987 : Int) * 1099511627776 ≤ (595840200388 : Int) * 2334860068933903705768519008256000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.hi))) = N3.frac (595840200388) 1099511627776 := root129_rup_cert (595840200388 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082P03.g.lo = N3.frac (297920100193) (549755813888) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (595840200386 : Int) * 549755813888 = (297920100193 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.lo))) = q11EdgeS005G034082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082P03.g.hi = N3.frac (148960050097) (274877906944) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (595840200388 : Int) * 274877906944 = (148960050097 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082P03AtanValue.hi))) = q11EdgeS005G034082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082P03.l.lo = N3.frac (-517569002843) (2199023255552) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-517569002843 : Int) * 2199023255552 = (-517569002843 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.lo) = q11EdgeS005G034082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082P03.l.hi = N3.frac (-64696125355) (274877906944) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-64696125355 : Int) * 274877906944 = (-64696125355 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082P03LogValue.hi) = q11EdgeS005G034082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082P03.a.lo = N3.frac (-1290873986779) (1099511627776) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1290873986779 : Int) * 1099511627776 = (-1290873986779 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082P03AtanValue.lo = q11EdgeS005G034082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082P03.a.hi = N3.frac (-1290873986777) (1099511627776) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1290873986777 : Int) * 1099511627776 = (-1290873986777 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082P03AtanValue.hi = q11EdgeS005G034082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082P03_exact : edge (q11EdgeS005G034082X - pinnedEdge 3) q11EdgeS005G034082Y = q11EdgeS005G034082P03 := by
  rw [q11EdgeS005G034082P03U_exact]
  exact q11EdgeS005G034082P03AtU_exact

end Li2Lean.P0.Q11Data
end
