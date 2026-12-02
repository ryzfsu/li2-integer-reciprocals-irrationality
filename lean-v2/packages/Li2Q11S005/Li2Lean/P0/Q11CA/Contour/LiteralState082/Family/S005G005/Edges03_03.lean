/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G005.Coordinates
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

def q11EdgeS005G005082P03U : Rat := ((58764370373033683119 : Rat) / 89093949467190811250)
def q11EdgeS005G005082P03LogArgument : Rat := ((13703880245383845557495718801326505568161 : Rat) / 7937731831662349839819506616433126562500)
def q11EdgeS005G005082P03AtanArgument : Rat := ((19588123457677894373 : Rat) / 33748463372500000000)
theorem q11EdgeS005G005082P03U_exact : q11EdgeS005G005082X - pinnedEdge 3 = q11EdgeS005G005082P03U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (20 : Int) * 356375797868763245000) * (89093949467190811250 : Int) = (58764370373033683119 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 3) = N3.frac (58764370373033683119) (89093949467190811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P03U = N3.frac (58764370373033683119) (89093949467190811250) := by simp only [q11EdgeS005G005082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58764370373033683119 : Int) * 89093949467190811250 = (58764370373033683119 : Int) * 89093949467190811250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 3) = q11EdgeS005G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P03LogArgument_exact : q11EdgeS005G005082P03U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P03LogArgument := by
  have hBridge1 : q11EdgeS005G005082P03U = N3.frac (58764370373033683119) (89093949467190811250) := by simp only [q11EdgeS005G005082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58764370373033683119 : Int) * (58764370373033683119 : Int) * (7937731831662349839819506616433126562500 : Int) = (3453251225339078893689468801326505568161 : Int) * 89093949467190811250 * 89093949467190811250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03U * q11EdgeS005G005082P03U) = N3.frac (3453251225339078893689468801326505568161) (7937731831662349839819506616433126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03U ^ 2) = (q11EdgeS005G005082P03U * q11EdgeS005G005082P03U) := pow_two q11EdgeS005G005082P03U
  have hBridge8 : (q11EdgeS005G005082P03U ^ 2) = N3.frac (3453251225339078893689468801326505568161) (7937731831662349839819506616433126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3453251225339078893689468801326505568161 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 7937731831662349839819506616433126562500) * (7937731831662349839819506616433126562500 : Int) = (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P03U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P03LogArgument = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := by simp only [q11EdgeS005G005082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 = (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P03U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P03AtanArgument_exact : q11EdgeS005G005082P03U / q11EdgeS005G005082Y = q11EdgeS005G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P03U = N3.frac (58764370373033683119) (89093949467190811250) := by simp only [q11EdgeS005G005082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (58764370373033683119 : Int) * 71275159573752649 * (33748463372500000000 : Int) = (19588123457677894373 : Int) * 89093949467190811250 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03U / q11EdgeS005G005082Y) = N3.frac (19588123457677894373) (33748463372500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P03AtanArgument = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19588123457677894373 : Int) * 33748463372500000000 = (19588123457677894373 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P03U / q11EdgeS005G005082Y) = q11EdgeS005G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P03LogK : Int := 1
def q11EdgeS005G005082P03LogDown : Rat := ((949110904411 : Rat) / 1099511627776)
def q11EdgeS005G005082P03LogUp : Rat := ((237277726103 : Rat) / 274877906944)
def q11EdgeS005G005082P03LogY : Rat := ((-150400723365 : Rat) / 2048622532187)
theorem q11EdgeS005G005082P03LogK_exact : logRed q11EdgeS005G005082P03LogArgument = q11EdgeS005G005082P03LogK := by
  have hBridge1 : q11EdgeS005G005082P03LogArgument = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := by simp only [q11EdgeS005G005082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7937731831662349839819506616433126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2192695721928989563935014362285027393559 : Int) * 13703880245383845557495718801326505568161 + (3785519620103806398774416178036966077758 : Int) * 7937731831662349839819506616433126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P03LogArgument.num = (13703880245383845557495718801326505568161 : Int) ∧ q11EdgeS005G005082P03LogArgument.den = (7937731831662349839819506616433126562500 : Nat) := N3.canonical hInt2 (-2192695721928989563935014362285027393559) (3785519620103806398774416178036966077758) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13703880245383845557495718801326505568161 := by decide +kernel
  have hInt6 : (13703880245383845557495718801326505568161 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13703880245383845557495718801326505568161 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7937731831662349839819506616433126562500 := by decide +kernel
  have hInt9 : (7937731831662349839819506616433126562500 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7937731831662349839819506616433126562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15875463663324699679639013232866253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13703880245383845557495718801326505568161 : Int) * 1 * (15875463663324699679639013232866253125000 : Int) = (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P03LogArgument / pow2z (1 : Int)) = N3.frac (13703880245383845557495718801326505568161) (15875463663324699679639013232866253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15875463663324699679639013232866253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13703880245383845557495718801326505568161 : Int) * 3 ≤ (4 : Int) * 15875463663324699679639013232866253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (15875463663324699679639013232866253125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 15875463663324699679639013232866253125000 ≤ (13703880245383845557495718801326505568161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13703880245383845557495718801326505568161 : Int) - (Nat.log2 7937731831662349839819506616433126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P03LogDown_exact : rdn (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK) = q11EdgeS005G005082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogArgument = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := by simp only [q11EdgeS005G005082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15875463663324699679639013232866253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13703880245383845557495718801326505568161 : Int) * 1 * (15875463663324699679639013232866253125000 : Int) = (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK) = N3.frac (13703880245383845557495718801326505568161) (15875463663324699679639013232866253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15875463663324699679639013232866253125000 : Nat) := by decide +kernel
  have hInt17 : (949110904411 : Int) * 15875463663324699679639013232866253125000 ≤ (13703880245383845557495718801326505568161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13703880245383845557495718801326505568161 : Int) * 1099511627776 < ((949110904411 : Int)+1) * 15875463663324699679639013232866253125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK)) = N3.frac (949110904411) 1099511627776 := root129_rdn_cert (949110904411 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P03LogDown = N3.frac (949110904411) (1099511627776) := by simp only [q11EdgeS005G005082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (949110904411 : Int) * 1099511627776 = (949110904411 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK)) = q11EdgeS005G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P03LogUp_exact : rup (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK) = q11EdgeS005G005082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogArgument = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := by simp only [q11EdgeS005G005082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7937731831662349839819506616433126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15875463663324699679639013232866253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13703880245383845557495718801326505568161 : Int) * 1 * (15875463663324699679639013232866253125000 : Int) = (13703880245383845557495718801326505568161 : Int) * 7937731831662349839819506616433126562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK) = N3.frac (13703880245383845557495718801326505568161) (15875463663324699679639013232866253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15875463663324699679639013232866253125000 : Nat) := by decide +kernel
  have hInt17 : ((949110904412 : Int)-1) * 15875463663324699679639013232866253125000 < (13703880245383845557495718801326505568161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13703880245383845557495718801326505568161 : Int) * 1099511627776 ≤ (949110904412 : Int) * 15875463663324699679639013232866253125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK)) = N3.frac (949110904412) 1099511627776 := root129_rup_cert (949110904412 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P03LogUp = N3.frac (237277726103) (274877906944) := by simp only [q11EdgeS005G005082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (949110904412 : Int) * 274877906944 = (237277726103 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P03LogArgument / pow2z q11EdgeS005G005082P03LogK)) = q11EdgeS005G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P03LogY_exact : logCoordinate q11EdgeS005G005082P03LogDown = q11EdgeS005G005082P03LogY := by
  have hBridge1 : q11EdgeS005G005082P03LogDown = N3.frac (949110904411) (1099511627776) := by simp only [q11EdgeS005G005082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((949110904411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-150400723365 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P03LogDown - (1 : Rat)) = N3.frac (-150400723365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((949110904411 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2048622532187 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P03LogDown + (1 : Rat)) = N3.frac (2048622532187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-150400723365 : Int) * 1099511627776 * (2048622532187 : Int) = (-150400723365 : Int) * 1099511627776 * (2048622532187 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P03LogDown - (1 : Rat)) / (q11EdgeS005G005082P03LogDown + (1 : Rat))) = N3.frac (-150400723365) (2048622532187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P03LogDown = ((q11EdgeS005G005082P03LogDown - (1 : Rat)) / (q11EdgeS005G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P03LogDown = N3.frac (-150400723365) (2048622532187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-150400723365 : Int) * 2048622532187 = (-150400723365 : Int) * 2048622532187 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P03LogDown = q11EdgeS005G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P03LogH0 : Rat := ((14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164 : Rat) / 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339)
def q11EdgeS005G005082P03LogH1 : Rat := ((3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171 : Rat) / 10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193)
def q11EdgeS005G005082P03LogH2 : Rat := ((816281855195756954814921388091405742807875303118333496505600170058233003424 : Rat) / 4065690921485624103418979398690739038155456833196236541216237454563254056495)
def q11EdgeS005G005082P03LogH3 : Rat := ((27795034687665278031674121629520325893164845970753 : Rat) / 193749444266247202743784238792100338341035714964571)
def q11EdgeS005G005082P03LogH4 : Rat := ((46368980471525471673341684 : Rat) / 415488573659043309249293931)
def q11EdgeS005G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P03LogP1 : Rat := ((22620377588715256923225 : Rat) / 4196854279384275851002969)
def q11EdgeS005G005082P03LogP2 : Rat := ((511681482256051461096072845828821293544400625 : Rat) / 17613585842386109340344021708372758031003246814961)
def q11EdgeS005G005082P03LogP3 : Rat := ((11574428333785389870621930916302491322786921474092125045964267015625 : Rat) / 73921653117920438243981443612558891602826487876295209840295226446604619209)
def q11EdgeS005G005082P03LogP4 : Rat := ((261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625 : Rat) / 310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521)
def q11EdgeS005G005082P03LogP5 : Rat := ((5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625 : Rat) / 1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849)
def q11EdgeS005G005082P03LogP6 : Rat := ((133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625 : Rat) / 5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681)
theorem q11EdgeS005G005082P03LogH6_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 6 0 = q11EdgeS005G005082P03LogH6 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P03LogH5_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 5 1 = q11EdgeS005G005082P03LogH5 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4196854279384275851002969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH6)) = q11EdgeS005G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 5 0 q11EdgeS005G005082P03LogH6 q11EdgeS005G005082P03LogH5 q11EdgeS005G005082P03LogH6_exact hBridge32
theorem q11EdgeS005G005082P03LogH4_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 4 2 = q11EdgeS005G005082P03LogH4 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH4 = N3.frac (46368980471525471673341684) (415488573659043309249293931) := by simp only [q11EdgeS005G005082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46165397073227034361032659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (1 : Int) * (46165397073227034361032659 : Int) = (22620377588715256923225 : Int) * 4196854279384275851002969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH5) = N3.frac (22620377588715256923225) (46165397073227034361032659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46165397073227034361032659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (415488573659043309249293931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46165397073227034361032659 + (22620377588715256923225 : Int) * 9) * (415488573659043309249293931 : Int) = (46368980471525471673341684 : Int) * 9 * 46165397073227034361032659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH5)) = N3.frac (46368980471525471673341684) (415488573659043309249293931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415488573659043309249293931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (415488573659043309249293931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46368980471525471673341684 : Int) * 415488573659043309249293931 = (46368980471525471673341684 : Int) * 415488573659043309249293931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH5)) = q11EdgeS005G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 4 1 q11EdgeS005G005082P03LogH5 q11EdgeS005G005082P03LogH4 q11EdgeS005G005082P03LogH5_exact hBridge32
theorem q11EdgeS005G005082P03LogH3_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 3 3 = q11EdgeS005G005082P03LogH3 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH3 = N3.frac (27795034687665278031674121629520325893164845970753) (193749444266247202743784238792100338341035714964571) := by simp only [q11EdgeS005G005082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH4 = N3.frac (46368980471525471673341684) (415488573659043309249293931) := by simp only [q11EdgeS005G005082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (415488573659043309249293931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (46368980471525471673341684 : Int) * (193749444266247202743784238792100338341035714964571 : Int) = (116542649629963353990658944934563273016886690100 : Int) * 4196854279384275851002969 * 415488573659043309249293931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH4) = N3.frac (116542649629963353990658944934563273016886690100) (193749444266247202743784238792100338341035714964571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 193749444266247202743784238792100338341035714964571 + (116542649629963353990658944934563273016886690100 : Int) * 7) * (193749444266247202743784238792100338341035714964571 : Int) = (27795034687665278031674121629520325893164845970753 : Int) * 7 * 193749444266247202743784238792100338341035714964571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH4)) = N3.frac (27795034687665278031674121629520325893164845970753) (193749444266247202743784238792100338341035714964571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27795034687665278031674121629520325893164845970753 : Int) * 193749444266247202743784238792100338341035714964571 = (27795034687665278031674121629520325893164845970753 : Int) * 193749444266247202743784238792100338341035714964571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH4)) = q11EdgeS005G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 3 2 q11EdgeS005G005082P03LogH4 q11EdgeS005G005082P03LogH3 q11EdgeS005G005082P03LogH4_exact hBridge32
theorem q11EdgeS005G005082P03LogH2_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 2 4 = q11EdgeS005G005082P03LogH2 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH2 = N3.frac (816281855195756954814921388091405742807875303118333496505600170058233003424) (4065690921485624103418979398690739038155456833196236541216237454563254056495) := by simp only [q11EdgeS005G005082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH3 = N3.frac (27795034687665278031674121629520325893164845970753) (193749444266247202743784238792100338341035714964571) := by simp only [q11EdgeS005G005082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (193749444266247202743784238792100338341035714964571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (813138184297124820683795879738147807631091366639247308243247490912650811299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (27795034687665278031674121629520325893164845970753 : Int) * (813138184297124820683795879738147807631091366639247308243247490912650811299 : Int) = (628734179726426826225101670651587035356787295817237652470535829116438425 : Int) * 4196854279384275851002969 * 193749444266247202743784238792100338341035714964571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH3) = N3.frac (628734179726426826225101670651587035356787295817237652470535829116438425) (813138184297124820683795879738147807631091366639247308243247490912650811299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (813138184297124820683795879738147807631091366639247308243247490912650811299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4065690921485624103418979398690739038155456833196236541216237454563254056495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 813138184297124820683795879738147807631091366639247308243247490912650811299 + (628734179726426826225101670651587035356787295817237652470535829116438425 : Int) * 5) * (4065690921485624103418979398690739038155456833196236541216237454563254056495 : Int) = (816281855195756954814921388091405742807875303118333496505600170058233003424 : Int) * 5 * 813138184297124820683795879738147807631091366639247308243247490912650811299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH3)) = N3.frac (816281855195756954814921388091405742807875303118333496505600170058233003424) (4065690921485624103418979398690739038155456833196236541216237454563254056495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4065690921485624103418979398690739038155456833196236541216237454563254056495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4065690921485624103418979398690739038155456833196236541216237454563254056495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (816281855195756954814921388091405742807875303118333496505600170058233003424 : Int) * 4065690921485624103418979398690739038155456833196236541216237454563254056495 = (816281855195756954814921388091405742807875303118333496505600170058233003424 : Int) * 4065690921485624103418979398690739038155456833196236541216237454563254056495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH3)) = q11EdgeS005G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 2 3 q11EdgeS005G005082P03LogH3 q11EdgeS005G005082P03LogH2 q11EdgeS005G005082P03LogH3_exact hBridge32
theorem q11EdgeS005G005082P03LogH1_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 1 5 = q11EdgeS005G005082P03LogH1 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH1 = N3.frac (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171) (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193) := by simp only [q11EdgeS005G005082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH2 = N3.frac (816281855195756954814921388091405742807875303118333496505600170058233003424) (4065690921485624103418979398690739038155456833196236541216237454563254056495) := by simp only [q11EdgeS005G005082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4065690921485624103418979398690739038155456833196236541216237454563254056495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (816281855195756954814921388091405742807875303118333496505600170058233003424 : Int) * (3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731 : Int) = (3692920756669002644324457710948100116278451944644502819574567573614858870430413073684240226024480 : Int) * 4196854279384275851002969 * 4065690921485624103418979398690739038155456833196236541216237454563254056495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH2) = N3.frac (3692920756669002644324457710948100116278451944644502819574567573614858870430413073684240226024480) (3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731 + (3692920756669002644324457710948100116278451944644502819574567573614858870430413073684240226024480 : Int) * 3) * (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 : Int) = (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171 : Int) * 3 * 3412622468498148278837683128432281253180295251428047404754811684734957342465277557399283300707746731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH2)) = N3.frac (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171) (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171 : Int) * 10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 = (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171 : Int) * 10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH2)) = q11EdgeS005G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 1 4 q11EdgeS005G005082P03LogH2 q11EdgeS005G005082P03LogH1 q11EdgeS005G005082P03LogH2_exact hBridge32
theorem q11EdgeS005G005082P03LogH0_exact : hsum (q11EdgeS005G005082P03LogY ^ 2) 0 6 = q11EdgeS005G005082P03LogH0 := by
  have hBridge1 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge8 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P03LogH0 = N3.frac (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164) (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339) := by simp only [q11EdgeS005G005082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P03LogH1 = N3.frac (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171) (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193) := by simp only [q11EdgeS005G005082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (22620377588715256923225 : Int) * (3423701230768155286770656501565125553529130607261980913213535387455801919076568796620336021385820171 : Int) * (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) = (25815138196974940627110515892591616769659751464670604697432869748717969046501100534774845371281865872736262361384201123825 : Int) * 4196854279384275851002969 * 10237867405494444836513049385296843759540885754284142214264435054204872027395832672197849902123240193 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH1) = N3.frac (25815138196974940627110515892591616769659751464670604697432869748717969046501100534774845371281865872736262361384201123825) (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 + (25815138196974940627110515892591616769659751464670604697432869748717969046501100534774845371281865872736262361384201123825 : Int) * 1) * (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) = (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164 : Int) * 1 * 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH1)) = N3.frac (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164) (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164 : Int) * 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 = (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164 : Int) * 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P03LogY ^ 2) * q11EdgeS005G005082P03LogH1)) = q11EdgeS005G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 0 5 q11EdgeS005G005082P03LogH1 q11EdgeS005G005082P03LogH0 q11EdgeS005G005082P03LogH1_exact hBridge32
theorem q11EdgeS005G005082P03LogP0_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P03LogP0 := by
  have hBridge1 : q11EdgeS005G005082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P03LogP1_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P03LogP1 := by
  have hBridge1 : q11EdgeS005G005082P03LogP1 = N3.frac (22620377588715256923225) (4196854279384275851002969) := by simp only [q11EdgeS005G005082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (22620377588715256923225 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 1 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP0 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22620377588715256923225 : Int) * 4196854279384275851002969 = (22620377588715256923225 : Int) * 4196854279384275851002969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP0 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 0 q11EdgeS005G005082P03LogP0 q11EdgeS005G005082P03LogP1 q11EdgeS005G005082P03LogP0_exact hBridge19
theorem q11EdgeS005G005082P03LogP2_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P03LogP2 := by
  have hBridge1 : q11EdgeS005G005082P03LogP2 = N3.frac (511681482256051461096072845828821293544400625) (17613585842386109340344021708372758031003246814961) := by simp only [q11EdgeS005G005082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP1 = N3.frac (22620377588715256923225) (4196854279384275851002969) := by simp only [q11EdgeS005G005082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17613585842386109340344021708372758031003246814961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22620377588715256923225 : Int) * (22620377588715256923225 : Int) * (17613585842386109340344021708372758031003246814961 : Int) = (511681482256051461096072845828821293544400625 : Int) * 4196854279384275851002969 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP1 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (511681482256051461096072845828821293544400625) (17613585842386109340344021708372758031003246814961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17613585842386109340344021708372758031003246814961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17613585842386109340344021708372758031003246814961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (511681482256051461096072845828821293544400625 : Int) * 17613585842386109340344021708372758031003246814961 = (511681482256051461096072845828821293544400625 : Int) * 17613585842386109340344021708372758031003246814961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP1 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 1 q11EdgeS005G005082P03LogP1 q11EdgeS005G005082P03LogP2 q11EdgeS005G005082P03LogP1_exact hBridge19
theorem q11EdgeS005G005082P03LogP3_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P03LogP3 := by
  have hBridge1 : q11EdgeS005G005082P03LogP3 = N3.frac (11574428333785389870621930916302491322786921474092125045964267015625) (73921653117920438243981443612558891602826487876295209840295226446604619209) := by simp only [q11EdgeS005G005082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP2 = N3.frac (511681482256051461096072845828821293544400625) (17613585842386109340344021708372758031003246814961) := by simp only [q11EdgeS005G005082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (17613585842386109340344021708372758031003246814961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (73921653117920438243981443612558891602826487876295209840295226446604619209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (511681482256051461096072845828821293544400625 : Int) * (22620377588715256923225 : Int) * (73921653117920438243981443612558891602826487876295209840295226446604619209 : Int) = (11574428333785389870621930916302491322786921474092125045964267015625 : Int) * 17613585842386109340344021708372758031003246814961 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP2 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (11574428333785389870621930916302491322786921474092125045964267015625) (73921653117920438243981443612558891602826487876295209840295226446604619209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73921653117920438243981443612558891602826487876295209840295226446604619209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (73921653117920438243981443612558891602826487876295209840295226446604619209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11574428333785389870621930916302491322786921474092125045964267015625 : Int) * 73921653117920438243981443612558891602826487876295209840295226446604619209 = (11574428333785389870621930916302491322786921474092125045964267015625 : Int) * 73921653117920438243981443612558891602826487876295209840295226446604619209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP2 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 2 q11EdgeS005G005082P03LogP2 q11EdgeS005G005082P03LogP3 q11EdgeS005G005082P03LogP2_exact hBridge19
theorem q11EdgeS005G005082P03LogP4_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P03LogP4 := by
  have hBridge1 : q11EdgeS005G005082P03LogP4 = N3.frac (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625) (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521) := by simp only [q11EdgeS005G005082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP3 = N3.frac (11574428333785389870621930916302491322786921474092125045964267015625) (73921653117920438243981443612558891602826487876295209840295226446604619209) := by simp only [q11EdgeS005G005082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (73921653117920438243981443612558891602826487876295209840295226446604619209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11574428333785389870621930916302491322786921474092125045964267015625 : Int) * (22620377588715256923225 : Int) * (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 : Int) = (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625 : Int) * 73921653117920438243981443612558891602826487876295209840295226446604619209 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP3 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625) (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625 : Int) * 310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 = (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625 : Int) * 310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP3 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 3 q11EdgeS005G005082P03LogP3 q11EdgeS005G005082P03LogP4 q11EdgeS005G005082P03LogP3_exact hBridge19
theorem q11EdgeS005G005082P03LogP5_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P03LogP5 := by
  have hBridge1 : q11EdgeS005G005082P03LogP5 = N3.frac (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625) (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849) := by simp only [q11EdgeS005G005082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP4 = N3.frac (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625) (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521) := by simp only [q11EdgeS005G005082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (261817939283749906229370146996731301670936777149008261822852390359669759141388290500390625 : Int) * (22620377588715256923225 : Int) * (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 : Int) = (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625 : Int) * 310238406227104388985243920766571023016390477402549764068619244066814303860479777945389390973431521 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP4 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625) (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625 : Int) * 1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 = (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625 : Int) * 1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP4 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 4 q11EdgeS005G005082P03LogP4 q11EdgeS005G005082P03LogP5 q11EdgeS005G005082P03LogP4_exact hBridge19
theorem q11EdgeS005G005082P03LogP6_exact : (q11EdgeS005G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P03LogP6 := by
  have hBridge1 : q11EdgeS005G005082P03LogP6 = N3.frac (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625) (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681) := by simp only [q11EdgeS005G005082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P03LogP5 = N3.frac (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625) (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849) := by simp only [q11EdgeS005G005082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge10 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge9.trans hBridge8
  have hInt11 : (1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5922420646097748245165150878651127798045873229751580562791583373835619709485211852691215605413664394098134765625 : Int) * (22620377588715256923225 : Int) * (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 : Int) = (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625 : Int) * 1302025382803580428259126752899148465129793703644063769861321867568281025713532273073670117434467358425735336224299489185849 * 4196854279384275851002969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P03LogP5 * (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625) (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625 : Int) * 5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 = (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625 : Int) * 5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P03LogP5 * (q11EdgeS005G005082P03LogY ^ 2)) = q11EdgeS005G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03LogY ^ 2) 5 q11EdgeS005G005082P03LogP5 q11EdgeS005G005082P03LogP6 q11EdgeS005G005082P03LogP5_exact hBridge19
def q11EdgeS005G005082P03LogPositive : QI := ⟨((75048740021 : Rat) / 137438953472), ((300194960085 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082P03LogPositive_exact : logPos q11EdgeS005G005082P03LogArgument q11EdgeS005G005082P03LogK = q11EdgeS005G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P03LogArgument q11EdgeS005G005082P03LogK q11EdgeS005G005082P03LogDown q11EdgeS005G005082P03LogUp q11EdgeS005G005082P03LogY q11EdgeS005G005082P03LogH0 q11EdgeS005G005082P03LogP6 q11EdgeS005G005082P03LogPositive
    q11EdgeS005G005082P03LogDown_exact q11EdgeS005G005082P03LogUp_exact q11EdgeS005G005082P03LogY_exact q11EdgeS005G005082P03LogH0_exact q11EdgeS005G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03LogDown = N3.frac (949110904411) (1099511627776) := by simp only [q11EdgeS005G005082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P03LogUp = N3.frac (237277726103) (274877906944) := by simp only [q11EdgeS005G005082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P03LogY = N3.frac (-150400723365) (2048622532187) := by simp only [q11EdgeS005G005082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P03LogH0 = N3.frac (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164) (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339) := by simp only [q11EdgeS005G005082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P03LogP6 = N3.frac (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625) (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681) := by simp only [q11EdgeS005G005082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (949110904411 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2048622532187 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-150400723365 : Int) * 1 < (0 : Int) * 2048622532187 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082P03LogY) = N3.frac (150400723365) (2048622532187) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-150400723365) (2048622532187))
  have hInt18 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-150400723365 : Int) * (14348094349036359651477504797783224733197390491549372073171973412999809251895356104345146137150422808555824960828678582168164 : Int) * (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) = (-2157963769004337282268516012611855048335246659259398479416594511359719206092081055377778398654059090222390985092956048595174455673951860 : Int) * 2048622532187 * 14322279210839384710850394281890633116427730740084701468474540543251091282848855003810371291779140942683088698467294381044339 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0) = N3.frac (-2157963769004337282268516012611855048335246659259398479416594511359719206092081055377778398654059090222390985092956048595174455673951860) (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2157963769004337282268516012611855048335246659259398479416594511359719206092081055377778398654059090222390985092956048595174455673951860 : Int) * (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) = (-4315927538008674564537032025223710096670493318518796958833189022719438412184162110755556797308118180444781970185912097190348911347903720 : Int) * 1 * 29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) = N3.frac (-4315927538008674564537032025223710096670493318518796958833189022719438412184162110755556797308118180444781970185912097190348911347903720) (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11194515089363043449161783085613085108472261518519775048256655115253113413468522460334339206776646456001296847797285464082997040020388611460213262414383328214347 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150400723365 : Int) * (133967391253934036431572200306515947713297572009168388223867668308967699513426087530365891943568326339124330372842748533672343994140625 : Int) * (11194515089363043449161783085613085108472261518519775048256655115253113413468522460334339206776646456001296847797285464082997040020388611460213262414383328214347 : Int) = (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 2048622532187 * 5464410799686156448864280981985931103114945336468299798206594680268058385417775704841859637405969282684029657023889415182674423196878366815891785681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) = N3.frac (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125) (11194515089363043449161783085613085108472261518519775048256655115253113413468522460334339206776646456001296847797285464082997040020388611460213262414383328214347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2048622532187 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-150400723365 : Int) * (-150400723365 : Int) * (4196854279384275851002969 : Int) = (22620377588715256923225 : Int) * 2048622532187 * 2048622532187 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) = N3.frac (22620377588715256923225) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082P03LogY ^ 2) = (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogY) := pow_two q11EdgeS005G005082P03LogY
  have hBridge39 : (q11EdgeS005G005082P03LogY ^ 2) = N3.frac (22620377588715256923225) (4196854279384275851002969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4196854279384275851002969 - (22620377588715256923225 : Int) * 1) * (4196854279384275851002969 : Int) = (4174233901795560594079744 : Int) * 1 * 4196854279384275851002969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2)) = N3.frac (4174233901795560594079744) (4196854279384275851002969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11194515089363043449161783085613085108472261518519775048256655115253113413468522460334339206776646456001296847797285464082997040020388611460213262414383328214347 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4196854279384275851002969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (11134178432098614126016408275195006217710159028554859291770552721384760410620503949866723778428109648451576807113453765104964113214271875008735478637035543068672 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4174233901795560594079744 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 4196854279384275851002969 * (11134178432098614126016408275195006217710159028554859291770552721384760410620503949866723778428109648451576807113453765104964113214271875008735478637035543068672 : Int) = (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 11194515089363043449161783085613085108472261518519775048256655115253113413468522460334339206776646456001296847797285464082997040020388611460213262414383328214347 * (4174233901795560594079744 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))) = N3.frac (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125) (11134178432098614126016408275195006217710159028554859291770552721384760410620503949866723778428109648451576807113453765104964113214271875008735478637035543068672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11134178432098614126016408275195006217710159028554859291770552721384760410620503949866723778428109648451576807113453765104964113214271875008735478637035543068672 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * (5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 : Int) = (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 1 * 11134178432098614126016408275195006217710159028554859291770552721384760410620503949866723778428109648451576807113453765104964113214271875008735478637035543068672 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2)))) = N3.frac (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125) (5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((237277726103 : Int) * 1099511627776 - (949110904411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (949110904411 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (949110904411 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (949110904411 : Int) = (1 : Int) * 1099511627776 * (949110904411 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) / q11EdgeS005G005082P03LogDown) = N3.frac (1) (949110904411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4315927538008674564537032025223710096670493318518796958833189022719438412184162110755556797308118180444781970185912097190348911347903720 : Int) * 5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 - (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393) * (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) = (-9007845523424650274473170794647411365932953224288632871197024523373624260461034091895030456873399731779225487324944800137948458519793649532338016358805322358215 : Int) * 29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 * 5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) = N3.frac (-9007845523424650274473170794647411365932953224288632871197024523373624260461034091895030456873399731779225487324944800137948458519793649532338016358805322358215) (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-9007845523424650274473170794647411365932953224288632871197024523373624260461034091895030456873399731779225487324944800137948458519793649532338016358805322358215 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) * (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Int) = (15944999986127918912862655463964146912314587041816465585713806177901411883221037740396294666903497278645172223261352291751717543404166529757506246969965361761116752907256102541 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogK : Rat) * L2.lo)) = N3.frac (15944999986127918912862655463964146912314587041816465585713806177901411883221037740396294666903497278645172223261352291751717543404166529757506246969965361761116752907256102541) (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4315927538008674564537032025223710096670493318518796958833189022719438412184162110755556797308118180444781970185912097190348911347903720 : Int) * 5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 + (20148792551913653481302722250324673258988472459677102000960844871704628323239242094028836551436102040706681588746789530859113596613863321533203125 : Int) * 29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393) * (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) = (-9007845523424207001037028694270822706043446081476935124802911627129603121873856590071919193547331097375093893080049253142996029150114749033212511365731591889465 : Int) * 29340943903599008364091387547894134292772776936538540665206270599856445217220903581099608369337233934346995399316390720697810615701639393 * 5567089216049307063008204137597503108855079514277429645885276360692380205310251974933361889214054824225788403556726882552482056607135937504367739318517771534336 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) = N3.frac (-9007845523424207001037028694270822706043446081476935124802911627129603121873856590071919193547331097375093893080049253142996029150114749033212511365731591889465) (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (949110904411 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-9007845523424207001037028694270822706043446081476935124802911627129603121873856590071919193547331097375093893080049253142996029150114749033212511365731591889465 : Int) * 949110904411 + (1 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) * (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) = (-9007845523359685583053167795648459585263431007962597247758925144134082089005755606006496142340474341322761702901170913888761733392211405983873546739033202729529 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 * 949110904411 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) / q11EdgeS005G005082P03LogDown)) = N3.frac (-9007845523359685583053167795648459585263431007962597247758925144134082089005755606006496142340474341322761702901170913888761733392211405983873546739033202729529) (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-9007845523359685583053167795648459585263431007962597247758925144134082089005755606006496142340474341322761702901170913888761733392211405983873546739033202729529 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696) * (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Int) = (15944999986158896491732113176316658393772589352492853447745506910083244147911444790460453343428297656577115527897891984304126905036850397811200863403323847431794913161021063539 : Int) * 61237981376542377693090245513572534197405874657051726104738039967616182258412771724266980781354603066483672439123995708077302622678495312548045132503695486877696 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) / q11EdgeS005G005082P03LogDown)) + ((q11EdgeS005G005082P03LogK : Rat) * L2.hi)) = N3.frac (15944999986158896491732113176316658393772589352492853447745506910083244147911444790460453343428297656577115527897891984304126905036850397811200863403323847431794913161021063539) (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (600389920168 : Int) * 29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 ≤ (15944999986127918912862655463964146912314587041816465585713806177901411883221037740396294666903497278645172223261352291751717543404166529757506246969965361761116752907256102541 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (15944999986127918912862655463964146912314587041816465585713806177901411883221037740396294666903497278645172223261352291751717543404166529757506246969965361761116752907256102541 : Int) * 1099511627776 < ((600389920168 : Int)+1) * 29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogK : Rat) * L2.lo))) = N3.frac (600389920168) 1099511627776 := root129_rdn_cert (600389920168 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((600389920170 : Int)-1) * 29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 < (15944999986158896491732113176316658393772589352492853447745506910083244147911444790460453343428297656577115527897891984304126905036850397811200863403323847431794913161021063539 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (15944999986158896491732113176316658393772589352492853447745506910083244147911444790460453343428297656577115527897891984304126905036850397811200863403323847431794913161021063539 : Int) * 1099511627776 ≤ (600389920170 : Int) * 29200545013686360212845919377123133753493249252820838024491329177673426751333604681142321005513478787652813167154310087240840255107162147783300939800117248000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) / q11EdgeS005G005082P03LogDown)) + ((q11EdgeS005G005082P03LogK : Rat) * L2.hi))) = N3.frac (600389920170) 1099511627776 := root129_rup_cert (600389920170 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082P03LogPositive.lo = N3.frac (75048740021) (137438953472) := by simp only [q11EdgeS005G005082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082P03LogPositive.hi = N3.frac (300194960085) (549755813888) := by simp only [q11EdgeS005G005082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (600389920168 : Int) * 137438953472 = (75048740021 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogK : Rat) * L2.lo))) = q11EdgeS005G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (600389920170 : Int) * 549755813888 = (300194960085 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082P03LogY * q11EdgeS005G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082P03LogY) * q11EdgeS005G005082P03LogP6) / ((1 : Rat) - (q11EdgeS005G005082P03LogY ^ 2))))) + ((q11EdgeS005G005082P03LogUp - q11EdgeS005G005082P03LogDown) / q11EdgeS005G005082P03LogDown)) + ((q11EdgeS005G005082P03LogK : Rat) * L2.hi))) = q11EdgeS005G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082P03LogValue : QI := ⟨((75048740021 : Rat) / 137438953472), ((300194960085 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082P03LogValue_exact : logI q11EdgeS005G005082P03LogArgument = q11EdgeS005G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P03LogArgument q11EdgeS005G005082P03LogK q11EdgeS005G005082P03LogPositive q11EdgeS005G005082P03LogValue q11EdgeS005G005082P03LogK_exact q11EdgeS005G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03LogArgument = N3.frac (13703880245383845557495718801326505568161) (7937731831662349839819506616433126562500) := by simp only [q11EdgeS005G005082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7937731831662349839819506616433126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7937731831662349839819506616433126562500 < (13703880245383845557495718801326505568161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P03LogPositive.lo = N3.frac (75048740021) (137438953472) := by simp only [q11EdgeS005G005082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P03LogPositive.hi = N3.frac (300194960085) (549755813888) := by simp only [q11EdgeS005G005082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P03LogValue.lo = N3.frac (75048740021) (137438953472) := by simp only [q11EdgeS005G005082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P03LogValue.hi = N3.frac (300194960085) (549755813888) := by simp only [q11EdgeS005G005082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (75048740021 : Int) * 137438953472 = (75048740021 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P03LogPositive.lo = q11EdgeS005G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (300194960085 : Int) * 549755813888 = (300194960085 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P03LogPositive.hi = q11EdgeS005G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P03AtanMagnitude : Rat := ((19588123457677894373 : Rat) / 33748463372500000000)
def q11EdgeS005G005082P03AtanReduced : Rat := ((19588123457677894373 : Rat) / 33748463372500000000)
def q11EdgeS005G005082P03AtanRatio : Rat := ((5427783542855788746 : Rat) / 87085050202677894373)
def q11EdgeS005G005082P03AtanDown : Rat := ((34264842843 : Rat) / 549755813888)
def q11EdgeS005G005082P03AtanUp : Rat := ((68529685687 : Rat) / 1099511627776)
def q11EdgeS005G005082P03AtanIndex : Nat := 2
theorem q11EdgeS005G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P03AtanArgument = q11EdgeS005G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P03AtanArgument = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 33748463372500000000 ≤ (19588123457677894373 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P03AtanMagnitude = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19588123457677894373 : Int) * 33748463372500000000 = (19588123457677894373 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P03AtanArgument = q11EdgeS005G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P03AtanMagnitude = q11EdgeS005G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P03AtanMagnitude = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (19588123457677894373 : Int) * 1 ≤ (1 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P03AtanReduced = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19588123457677894373 : Int) * 33748463372500000000 = (19588123457677894373 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P03AtanMagnitude = q11EdgeS005G005082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P03AtanIndex_exact : atIdx q11EdgeS005G005082P03AtanReduced = q11EdgeS005G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P03AtanReduced = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 33748463372500000000 ≤ (19588123457677894373 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 33748463372500000000 ≤ (19588123457677894373 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (19588123457677894373 : Int) * 8 < (5 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G005082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G005082P03AtanIndex]
theorem q11EdgeS005G005082P03AtanRatio_exact : (q11EdgeS005G005082P03AtanReduced - (q11EdgeS005G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P03AtanReduced * ((q11EdgeS005G005082P03AtanIndex : Rat) / 4)) = q11EdgeS005G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P03AtanReduced = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G005082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G005082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19588123457677894373 : Int) * 2 - (1 : Int) * 33748463372500000000) * (33748463372500000000 : Int) = (2713891771427894373 : Int) * 33748463372500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P03AtanReduced - ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2713891771427894373) (33748463372500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (67496926745000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19588123457677894373 : Int) * (1 : Int) * (67496926745000000000 : Int) = (19588123457677894373 : Int) * 33748463372500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P03AtanReduced * ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (19588123457677894373) (67496926745000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67496926745000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67496926745000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 67496926745000000000 + (19588123457677894373 : Int) * 1) * (67496926745000000000 : Int) = (87085050202677894373 : Int) * 1 * 67496926745000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P03AtanReduced * ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (87085050202677894373) (67496926745000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (33748463372500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (67496926745000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87085050202677894373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87085050202677894373 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2713891771427894373 : Int) * 67496926745000000000 * (87085050202677894373 : Int) = (5427783542855788746 : Int) * 33748463372500000000 * (87085050202677894373 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P03AtanReduced - ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P03AtanReduced * ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5427783542855788746) (87085050202677894373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P03AtanRatio = N3.frac (5427783542855788746) (87085050202677894373) := by simp only [q11EdgeS005G005082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (87085050202677894373 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (87085050202677894373 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5427783542855788746 : Int) * 87085050202677894373 = (5427783542855788746 : Int) * 87085050202677894373 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P03AtanReduced - ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P03AtanReduced * ((q11EdgeS005G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P03AtanDown_exact : rdn q11EdgeS005G005082P03AtanRatio = q11EdgeS005G005082P03AtanDown := by
  have hBridge1 : q11EdgeS005G005082P03AtanRatio = N3.frac (5427783542855788746) (87085050202677894373) := by simp only [q11EdgeS005G005082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (87085050202677894373 : Nat) := by decide +kernel
  have hInt3 : (68529685686 : Int) * 87085050202677894373 ≤ (5427783542855788746 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5427783542855788746 : Int) * 1099511627776 < ((68529685686 : Int)+1) * 87085050202677894373 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P03AtanRatio) = N3.frac (68529685686) 1099511627776 := root129_rdn_cert (68529685686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68529685686 : Int) * 549755813888 = (34264842843 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P03AtanRatio) = q11EdgeS005G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P03AtanUp_exact : rup q11EdgeS005G005082P03AtanRatio = q11EdgeS005G005082P03AtanUp := by
  have hBridge1 : q11EdgeS005G005082P03AtanRatio = N3.frac (5427783542855788746) (87085050202677894373) := by simp only [q11EdgeS005G005082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (87085050202677894373 : Nat) := by decide +kernel
  have hInt3 : ((68529685687 : Int)-1) * 87085050202677894373 < (5427783542855788746 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5427783542855788746 : Int) * 1099511627776 ≤ (68529685687 : Int) * 87085050202677894373 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P03AtanRatio) = N3.frac (68529685687) 1099511627776 := root129_rup_cert (68529685687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P03AtanUp = N3.frac (68529685687) (1099511627776) := by simp only [q11EdgeS005G005082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68529685687 : Int) * 1099511627776 = (68529685687 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P03AtanRatio) = q11EdgeS005G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P03AtanH0 : Rat := ((12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289 : Rat) / (5 * 2 ^ 390))
def q11EdgeS005G005082P03AtanH1 : Rat := ((41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557 : Rat) / (15 * 2 ^ 312))
def q11EdgeS005G005082P03AtanH2 : Rat := ((27530612575316269008650073461108951306460957448890355852611048506525209 : Rat) / (5 * 2 ^ 234))
def q11EdgeS005G005082P03AtanH3 : Rat := ((91068739959619978103111182217560357881623944485 : Rat) / (7 * 2 ^ 156))
def q11EdgeS005G005082P03AtanH4 : Rat := ((301270844440430075958013 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P03AtanP1 : Rat := ((1174079455055488322649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G005082P03AtanP2 : Rat := ((1378462566783392424232283106540399526377201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G005082P03AtanP3 : Rat := ((1618424579223435056159013332063242422548828005578439915165525449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G005082P03AtanP4 : Rat := ((1900159048023058619198090792504794455418025468093765456678129999841315159355732594401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G005082P03AtanP5 : Rat := ((2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G005082P03AtanP6 : Rat := ((2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G005082P03AtanH6_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 6 0 = q11EdgeS005G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P03AtanH5_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 5 1 = q11EdgeS005G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1174079455055488322649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH6)) = q11EdgeS005G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 5 0 q11EdgeS005G005082P03AtanH6 q11EdgeS005G005082P03AtanH5 q11EdgeS005G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_596f396a96769f24 : q11EdgeS005G005082P03AtanH4 = N3.frac (301270844440430075958013) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanH4_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 4 2 = q11EdgeS005G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH4 = N3.frac (301270844440430075958013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_596f396a96769f24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1174079455055488322649 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-106734495914135302059 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH5) = N3.frac (-106734495914135302059) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-106734495914135302059 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301270844440430075958013 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH5)) = N3.frac (301270844440430075958013) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301270844440430075958013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301270844440430075958013 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH5)) = q11EdgeS005G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 4 1 q11EdgeS005G005082P03AtanH5 q11EdgeS005G005082P03AtanH4 q11EdgeS005G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_57754375a5a845ec : q11EdgeS005G005082P03AtanH3 = N3.frac (91068739959619978103111182217560357881623944485) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanH3_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 3 3 = q11EdgeS005G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH3 = N3.frac (91068739959619978103111182217560357881623944485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57754375a5a845ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH4 = N3.frac (301270844440430075958013) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_596f396a96769f24
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1174079455055488322649 : Int) * (301270844440430075958013 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-39301767651636326374159975315332978124548493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH4) = N3.frac (-39301767651636326374159975315332978124548493) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-39301767651636326374159975315332978124548493 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91068739959619978103111182217560357881623944485 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH4)) = N3.frac (91068739959619978103111182217560357881623944485) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91068739959619978103111182217560357881623944485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91068739959619978103111182217560357881623944485 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH4)) = q11EdgeS005G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 3 2 q11EdgeS005G005082P03AtanH4 q11EdgeS005G005082P03AtanH3 q11EdgeS005G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00110cddb3750629 : q11EdgeS005G005082P03AtanH2 = N3.frac (27530612575316269008650073461108951306460957448890355852611048506525209) (((5 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanH2_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 2 4 = q11EdgeS005G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH2 = N3.frac (27530612575316269008650073461108951306460957448890355852611048506525209) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00110cddb3750629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH3 = N3.frac (91068739959619978103111182217560357881623944485) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57754375a5a845ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1174079455055488322649 : Int) * (91068739959619978103111182217560357881623944485 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (-15274562369197228217789997599830100668695687958238073607809677734395 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH3) = N3.frac (-15274562369197228217789997599830100668695687958238073607809677734395) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 234 : Nat) : Int) + (-15274562369197228217789997599830100668695687958238073607809677734395 : Int) * 5) * (((5 * 2 ^ 234 : Nat) : Int) : Int) = (27530612575316269008650073461108951306460957448890355852611048506525209 : Int) * 5 * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH3)) = N3.frac (27530612575316269008650073461108951306460957448890355852611048506525209) (((5 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (27530612575316269008650073461108951306460957448890355852611048506525209 : Int) * ((5 * 2 ^ 234 : Nat) : Int) = (27530612575316269008650073461108951306460957448890355852611048506525209 : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH3)) = q11EdgeS005G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 2 3 q11EdgeS005G005082P03AtanH3 q11EdgeS005G005082P03AtanH2 q11EdgeS005G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8836c8736c8edbf7 : q11EdgeS005G005082P03AtanH1 = N3.frac (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557) (((15 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanH1_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 1 5 = q11EdgeS005G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH1 = N3.frac (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8836c8736c8edbf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH2 = N3.frac (27530612575316269008650073461108951306460957448890355852611048506525209) (((5 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00110cddb3750629
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1174079455055488322649 : Int) * (27530612575316269008650073461108951306460957448890355852611048506525209 : Int) * (((5 * 2 ^ 312 : Nat) : Int) : Int) = (-32323126609771099083613034482899615893658784543806315039435128150093788675113355378844158641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((5 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH2) = N3.frac (-32323126609771099083613034482899615893658784543806315039435128150093788675113355378844158641) (((5 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((5 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 312 : Nat) : Int) + (-32323126609771099083613034482899615893658784543806315039435128150093788675113355378844158641 : Int) * 3) * (((15 * 2 ^ 312 : Nat) : Int) : Int) = (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557 : Int) * 3 * ((5 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH2)) = N3.frac (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557) (((15 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557 : Int) * ((15 * 2 ^ 312 : Nat) : Int) = (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557 : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH2)) = q11EdgeS005G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 1 4 q11EdgeS005G005082P03AtanH2 q11EdgeS005G005082P03AtanH1 q11EdgeS005G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0dafc30cec84517 : q11EdgeS005G005082P03AtanH0 = N3.frac (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289) (((5 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanH0_exact : hsum (-q11EdgeS005G005082P03AtanDown ^ 2) 0 6 = q11EdgeS005G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge8 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (-1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P03AtanH0 = N3.frac (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0dafc30cec84517
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P03AtanH1 = N3.frac (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557) (((15 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8836c8736c8edbf7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-1174079455055488322649 : Int) * (41621527415500961749526928595175365890653096348646955467909851018327447653127795676499445784557 : Int) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (-16288993408856145488411979760791655650442217320786365242232491310774667110358595340308412858354159483666060585843831 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((15 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH1) = N3.frac (-16288993408856145488411979760791655650442217320786365242232491310774667110358595340308412858354159483666060585843831) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 390 : Nat) : Int) + (-16288993408856145488411979760791655650442217320786365242232491310774667110358595340308412858354159483666060585843831 : Int) * 1) * (((5 * 2 ^ 390 : Nat) : Int) : Int) = (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289 : Int) * 1 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH1)) = N3.frac (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289) (((5 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289 : Int) * ((5 * 2 ^ 390 : Nat) : Int) = (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289 : Int) * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P03AtanDown ^ 2)) * q11EdgeS005G005082P03AtanH1)) = q11EdgeS005G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P03AtanDown ^ 2) 0 5 q11EdgeS005G005082P03AtanH1 q11EdgeS005G005082P03AtanH0 q11EdgeS005G005082P03AtanH1_exact hBridge33
theorem q11EdgeS005G005082P03AtanP0_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f69d8401c203c3c : q11EdgeS005G005082P03AtanP1 = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP1_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP1 = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f69d8401c203c3c
  have hBridge2 : q11EdgeS005G005082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP0 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1174079455055488322649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1174079455055488322649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP0 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 0 q11EdgeS005G005082P03AtanP0 q11EdgeS005G005082P03AtanP1 q11EdgeS005G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e0c643c0c8ecfb53 : q11EdgeS005G005082P03AtanP2 = N3.frac (1378462566783392424232283106540399526377201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP2_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP2 = N3.frac (1378462566783392424232283106540399526377201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0c643c0c8ecfb53
  have hBridge2 : q11EdgeS005G005082P03AtanP1 = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7f69d8401c203c3c
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1174079455055488322649 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1378462566783392424232283106540399526377201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP1 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (1378462566783392424232283106540399526377201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1378462566783392424232283106540399526377201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1378462566783392424232283106540399526377201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP1 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 1 q11EdgeS005G005082P03AtanP1 q11EdgeS005G005082P03AtanP2 q11EdgeS005G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32588bd185922aa9 : q11EdgeS005G005082P03AtanP3 = N3.frac (1618424579223435056159013332063242422548828005578439915165525449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP3_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP3 = N3.frac (1618424579223435056159013332063242422548828005578439915165525449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32588bd185922aa9
  have hBridge2 : q11EdgeS005G005082P03AtanP2 = N3.frac (1378462566783392424232283106540399526377201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e0c643c0c8ecfb53
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1378462566783392424232283106540399526377201 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1618424579223435056159013332063242422548828005578439915165525449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP2 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (1618424579223435056159013332063242422548828005578439915165525449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1618424579223435056159013332063242422548828005578439915165525449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1618424579223435056159013332063242422548828005578439915165525449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP2 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 2 q11EdgeS005G005082P03AtanP2 q11EdgeS005G005082P03AtanP3 q11EdgeS005G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_15d65be24d939bc0 : q11EdgeS005G005082P03AtanP4 = N3.frac (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP4_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP4 = N3.frac (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15d65be24d939bc0
  have hBridge2 : q11EdgeS005G005082P03AtanP3 = N3.frac (1618424579223435056159013332063242422548828005578439915165525449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_32588bd185922aa9
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1618424579223435056159013332063242422548828005578439915165525449 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP3 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP3 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 3 q11EdgeS005G005082P03AtanP3 q11EdgeS005G005082P03AtanP4 q11EdgeS005G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0b4d2c5d389aeb7 : q11EdgeS005G005082P03AtanP5 = N3.frac (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP5_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP5 = N3.frac (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0b4d2c5d389aeb7
  have hBridge2 : q11EdgeS005G005082P03AtanP4 = N3.frac (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_15d65be24d939bc0
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1900159048023058619198090792504794455418025468093765456678129999841315159355732594401 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP4 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP4 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 4 q11EdgeS005G005082P03AtanP4 q11EdgeS005G005082P03AtanP5 q11EdgeS005G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_488e213247f07057 : q11EdgeS005G005082P03AtanP6 = N3.frac (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanP6_exact : (q11EdgeS005G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P03AtanP6 = N3.frac (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488e213247f07057
  have hBridge2 : q11EdgeS005G005082P03AtanP5 = N3.frac (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0b4d2c5d389aeb7
  have hBridge3 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34264842843 : Int) * (34264842843 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1174079455055488322649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P03AtanDown ^ 2) = (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanDown) := pow_two q11EdgeS005G005082P03AtanDown
  have hBridge10 : (q11EdgeS005G005082P03AtanDown ^ 2) = N3.frac (1174079455055488322649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2230937699621668129402267136958451246643519284377309679618571093278328297952777889922887872620888538888249 : Int) * (1174079455055488322649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P03AtanP5 * (q11EdgeS005G005082P03AtanDown ^ 2)) = N3.frac (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P03AtanP5 * (q11EdgeS005G005082P03AtanDown ^ 2)) = q11EdgeS005G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P03AtanDown ^ 2) 5 q11EdgeS005G005082P03AtanP5 q11EdgeS005G005082P03AtanP6 q11EdgeS005G005082P03AtanP5_exact hBridge19
def q11EdgeS005G005082P03AtanSeries : QI := ⟨((1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929 : Rat) / (65 * 2 ^ 507)), ((1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679 : Rat) / (65 * 2 ^ 507))⟩
def q11EdgeS005G005082P03AtanShifted : QI := ⟨((1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Rat) / (6198883056640625 * 2 ^ 507)), ((273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Rat) / (1239776611328125 * 2 ^ 507))⟩
def q11EdgeS005G005082P03AtanPositive : QI := ⟨((1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Rat) / (6198883056640625 * 2 ^ 507)), ((273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Rat) / (1239776611328125 * 2 ^ 507))⟩
def q11EdgeS005G005082P03AtanValue : QI := ⟨((144556772519 : Rat) / 274877906944), ((289113545039 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6cfd141084d23f6f : q11EdgeS005G005082P03AtanSeries.lo = N3.frac (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8548a28a329e4021 : q11EdgeS005G005082P03AtanSeries.hi = N3.frac (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679) (((65 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanSeries_exact : atser q11EdgeS005G005082P03AtanRatio = q11EdgeS005G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P03AtanRatio q11EdgeS005G005082P03AtanDown q11EdgeS005G005082P03AtanUp q11EdgeS005G005082P03AtanH0 q11EdgeS005G005082P03AtanP6 q11EdgeS005G005082P03AtanSeries
    q11EdgeS005G005082P03AtanDown_exact q11EdgeS005G005082P03AtanUp_exact q11EdgeS005G005082P03AtanH0_exact q11EdgeS005G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03AtanDown = N3.frac (34264842843) (549755813888) := by simp only [q11EdgeS005G005082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P03AtanUp = N3.frac (68529685687) (1099511627776) := by simp only [q11EdgeS005G005082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P03AtanH0 = N3.frac (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289) (((5 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a0dafc30cec84517
  have hBridge7 : q11EdgeS005G005082P03AtanP6 = N3.frac (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488e213247f07057
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (34264842843 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((5 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (34264842843 : Int) * (12592352989437377202440880852285164761975074349228156568501221398047856299768748800312256788704818845574454896312337289 : Int) * (((5 * 2 ^ 429 : Nat) : Int) : Int) = (431474996206652968831747778402039067989437424859543283170292515257658543104623674885444268191630475260393383077534097449593672627 : Int) * 549755813888 * ((5 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) = N3.frac (431474996206652968831747778402039067989437424859543283170292515257658543104623674885444268191630475260393383077534097449593672627) (((5 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34264842843 : Int) * (2619298118634552814445908242320462079710933715964793639349178301632239943447647636492864931234716845359498768327192344266651601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) = N3.frac (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat)) = N3.frac (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((431474996206652968831747778402039067989437424859543283170292515257658543104623674885444268191630475260393383077534097449593672627 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) - ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat))) = N3.frac (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((431474996206652968831747778402039067989437424859543283170292515257658543104623674885444268191630475260393383077534097449593672627 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (89749838393978521936572386047508994804436082646323654173225615306614352044300853862468408559583574651847959133983311679729569194099341643 : Int) * ((5 * 2 ^ 429 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (1695269106155128050609471964554021664397347086850567918429851947461842068888264517352054615273334127510085665675537922307597389455883381754597935238602359 : Int) * ((5 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) + ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat))) = N3.frac (1695269106155128050609471964554021664397347086850567918429851947461842068888264517352054615273334127510085665675537922307597389455883381754597935238602359) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((68529685687 : Int) * 549755813888 - (34264842843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P03AtanUp - q11EdgeS005G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((1695269106155128050609471964554021664397347086850567918429851947461842068888264517352054615273334127510085665675537922307597389455883381754597935238602359 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 507 : Nat) : Int)) * (((65 * 2 ^ 507 : Nat) : Int) : Int) = (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679 : Int) * ((65 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) + ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P03AtanUp - q11EdgeS005G005082P03AtanDown)) = N3.frac (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679) (((65 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P03AtanSeries.lo = N3.frac (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cfd141084d23f6f
  have hBridge52 : q11EdgeS005G005082P03AtanSeries.hi = N3.frac (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8548a28a329e4021
  have hInt53 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) - ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat))) = q11EdgeS005G005082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679 : Int) * ((65 * 2 ^ 507 : Nat) : Int) = (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679 : Int) * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanH0) + ((q11EdgeS005G005082P03AtanDown * q11EdgeS005G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P03AtanUp - q11EdgeS005G005082P03AtanDown)) = q11EdgeS005G005082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e662956f1fea5117 : q11EdgeS005G005082P03AtanShifted.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c67bdbc5bc95c701 : q11EdgeS005G005082P03AtanShifted.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanShifted_exact : atanS q11EdgeS005G005082P03AtanReduced = q11EdgeS005G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P03AtanReduced q11EdgeS005G005082P03AtanRatio q11EdgeS005G005082P03AtanIndex q11EdgeS005G005082P03AtanSeries q11EdgeS005G005082P03AtanShifted
    q11EdgeS005G005082P03AtanIndex_exact q11EdgeS005G005082P03AtanRatio_exact q11EdgeS005G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P03AtanSeries.lo = N3.frac (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cfd141084d23f6f
  have hBridge9 : q11EdgeS005G005082P03AtanSeries.hi = N3.frac (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679) (((65 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8548a28a329e4021
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt12 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((463647609000806116214 : Int) * ((65 * 2 ^ 507 : Nat) : Int) + (1695269106155127153111088024768802298673486611760619874069025484225300336632111451208534172264795502826000069839791403828006049622766584458905994245185929 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) = (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * 1000000000000000000000 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G005082P03AtanSeries.lo) = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((65 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt17 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt18 : ((463647609000806116215 : Int) * ((65 * 2 ^ 507 : Nat) : Int) + (1695269106179897783979899149007122716635696184735536043341134067189118094568885753072670431350948860993865814372484791267911284779150486053811038088322679 : Int) * 1000000000000000000000) * (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) = (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * 1000000000000000000000 * ((65 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G005082P03AtanSeries.hi) = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P03AtanShifted.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e662956f1fea5117
  have hBridge21 : q11EdgeS005G005082P03AtanShifted.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c67bdbc5bc95c701
  have hInt22 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G005082P03AtanSeries.lo) = q11EdgeS005G005082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt27 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt28 : (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G005082P03AtanSeries.hi) = q11EdgeS005G005082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cbc98358948f4efb : q11EdgeS005G005082P03AtanPositive.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae58a725a9d127f9 : q11EdgeS005G005082P03AtanPositive.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P03AtanPositive_exact : atanP q11EdgeS005G005082P03AtanMagnitude = q11EdgeS005G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P03AtanMagnitude q11EdgeS005G005082P03AtanReduced q11EdgeS005G005082P03AtanShifted q11EdgeS005G005082P03AtanPositive
    q11EdgeS005G005082P03AtanReduced_exact q11EdgeS005G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03AtanMagnitude = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (19588123457677894373 : Int) * 1 ≤ (1 : Int) * 33748463372500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P03AtanShifted.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e662956f1fea5117
  have hBridge10 : q11EdgeS005G005082P03AtanShifted.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c67bdbc5bc95c701
  have hBridge11 : q11EdgeS005G005082P03AtanPositive.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbc98358948f4efb
  have hBridge12 : q11EdgeS005G005082P03AtanPositive.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae58a725a9d127f9
  have hInt13 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt14 : (((6198883056640625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt15 : (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) = (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P03AtanShifted.lo = q11EdgeS005G005082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt18 : (((1239776611328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt19 : (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) = (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P03AtanShifted.hi = q11EdgeS005G005082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P03AtanValue_exact : atanI q11EdgeS005G005082P03AtanArgument = q11EdgeS005G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P03AtanArgument q11EdgeS005G005082P03AtanMagnitude q11EdgeS005G005082P03AtanPositive q11EdgeS005G005082P03AtanValue
    q11EdgeS005G005082P03AtanMagnitude_exact q11EdgeS005G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03AtanArgument = N3.frac (19588123457677894373) (33748463372500000000) := by simp only [q11EdgeS005G005082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (33748463372500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 33748463372500000000 ≤ (19588123457677894373 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P03AtanPositive.lo = N3.frac (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073) (((6198883056640625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbc98358948f4efb
  have hBridge10 : q11EdgeS005G005082P03AtanPositive.hi = N3.frac (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851) (((1239776611328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae58a725a9d127f9
  have hInt11 : 0 < ((6198883056640625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt12 : (578227090076 : Int) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) ≤ (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 536158369197058760637039895375393063629083964372701206456244254195832065753695549445033548083904378247560516859790737097454855053677109701466431659227445127261766811648 rfl
  have hInt13 : (1365902981638490282442533862910914579672313825556906165865625500762035742620913519700759820880269439623398912379839759579056019288975724040649807072162047661996646134073 : Int) * 1099511627776 < ((578227090076 : Int)+1) * ((6198883056640625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2061136424665846775872448999812521302753749690324554791058574336212477220944349446495061129664920941757415489833219573151557860711490743673366994772772554872738233188351 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P03AtanPositive.lo) = N3.frac (578227090076) 1099511627776 := root129_rdn_cert (578227090076 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((578227090078 : Int)-1) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) < (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107250496315871678334798340026827189767735919825316648557571529745344922645138143710119631488172592533819949571188575664267755221973425724122241170651648179273126117375 rfl
  have hInt17 : (273180596328170518778241531609588012337979902853471874084581228173397445021246823013003070672335325807379644988572568272229825156934648313564030693485115611314042005851 : Int) * 1099511627776 ≤ (578227090078 : Int) * ((1239776611328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 412208462456709428967099439010755683508830811114134550945392188336316934694470855477899304061592471467175251767413486385534787931060144950844444115748351820726873882624 rfl
  have hBridge18 : (rup q11EdgeS005G005082P03AtanPositive.hi) = N3.frac (578227090078) 1099511627776 := root129_rup_cert (578227090078 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P03AtanValue.lo = N3.frac (144556772519) (274877906944) := by simp only [q11EdgeS005G005082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P03AtanValue.hi = N3.frac (289113545039) (549755813888) := by simp only [q11EdgeS005G005082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (578227090076 : Int) * 274877906944 = (144556772519 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P03AtanPositive.lo) = q11EdgeS005G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (578227090078 : Int) * 549755813888 = (289113545039 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P03AtanPositive.hi) = q11EdgeS005G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P03 : EV := ⟨⟨((64939800485 : Rat) / 549755813888), ((64939800487 : Rat) / 549755813888)⟩, ⟨((75048740021 : Rat) / 274877906944), ((300194960085 : Rat) / 1099511627776)⟩, ⟨((144556772519 : Rat) / 274877906944), ((289113545039 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G005082P03AtU_exact : edge q11EdgeS005G005082P03U q11EdgeS005G005082Y = q11EdgeS005G005082P03 := by
  refine q11Edge082_exact q11EdgeS005G005082P03U q11EdgeS005G005082Y q11EdgeS005G005082P03LogArgument q11EdgeS005G005082P03AtanArgument q11EdgeS005G005082P03LogValue q11EdgeS005G005082P03AtanValue q11EdgeS005G005082P03
    q11EdgeS005G005082P03LogArgument_exact q11EdgeS005G005082P03AtanArgument_exact q11EdgeS005G005082P03LogValue_exact q11EdgeS005G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P03U = N3.frac (58764370373033683119) (89093949467190811250) := by simp only [q11EdgeS005G005082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (89093949467190811250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 89093949467190811250 ≤ (58764370373033683119 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P03LogValue.lo = N3.frac (75048740021) (137438953472) := by simp only [q11EdgeS005G005082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P03LogValue.hi = N3.frac (300194960085) (549755813888) := by simp only [q11EdgeS005G005082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (75048740021 : Int) * (274877906944 : Int) = (75048740021 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) = N3.frac (75048740021) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (300194960085 : Int) * (1099511627776 : Int) = (300194960085 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) = N3.frac (300194960085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P03AtanValue.lo = N3.frac (144556772519) (274877906944) := by simp only [q11EdgeS005G005082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P03AtanValue.hi = N3.frac (289113545039) (549755813888) := by simp only [q11EdgeS005G005082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((75048740021 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-199829166923 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-199829166923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (24489958350915914195869368320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58764370373033683119 : Int) * (-199829166923 : Int) * (24489958350915914195869368320000 : Int) = (-11742835176397943641888138272837 : Int) * 89093949467190811250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-11742835176397943641888138272837) (24489958350915914195869368320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (144556772519 : Int) * (153062239693224463724183552 : Int) = (91473167673830363631140625 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.lo) = N3.frac (91473167673830363631140625) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (24489958350915914195869368320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (24489958350915914195869368320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-11742835176397943641888138272837 : Int) * 153062239693224463724183552 + (91473167673830363631140625 : Int) * 24489958350915914195869368320000) * (24489958350915914195869368320000 : Int) = (2892871651414914539094361727163 : Int) * 24489958350915914195869368320000 * 153062239693224463724183552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.lo)) = N3.frac (2892871651414914539094361727163) (24489958350915914195869368320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((300194960085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-799316667691 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-799316667691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (89093949467190811250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (58764370373033683119 : Int) * (-799316667691 : Int) * (97959833403663656783477473280000 : Int) = (-46971340705533010197179519408229 : Int) * 89093949467190811250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-46971340705533010197179519408229) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7466450716742656767033344 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (289113545039 : Int) * (7466450716742656767033344 : Int) = (4462105740202280754890625 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.hi) = N3.frac (4462105740202280754890625) (7466450716742656767033344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7466450716742656767033344 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-46971340705533010197179519408229 : Int) * 7466450716742656767033344 + (4462105740202280754890625 : Int) * 97959833403663656783477473280000) * (97959833403663656783477473280000 : Int) = (11571486605920913306985480591771 : Int) * 97959833403663656783477473280000 * 7466450716742656767033344 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.hi)) = N3.frac (11571486605920913306985480591771) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (24489958350915914195869368320000 : Nat) := by decide +kernel
  have hInt79 : (129879600970 : Int) * 24489958350915914195869368320000 ≤ (2892871651414914539094361727163 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2892871651414914539094361727163 : Int) * 1099511627776 < ((129879600970 : Int)+1) * 24489958350915914195869368320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.lo))) = N3.frac (129879600970) 1099511627776 := root129_rdn_cert (129879600970 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (97959833403663656783477473280000 : Nat) := by decide +kernel
  have hInt83 : ((129879600974 : Int)-1) * 97959833403663656783477473280000 < (11571486605920913306985480591771 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (11571486605920913306985480591771 : Int) * 1099511627776 ≤ (129879600974 : Int) * 97959833403663656783477473280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.hi))) = N3.frac (129879600974) 1099511627776 := root129_rup_cert (129879600974 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P03.g.lo = N3.frac (64939800485) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (129879600970 : Int) * 549755813888 = (64939800485 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.lo))) = q11EdgeS005G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P03.g.hi = N3.frac (64939800487) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (129879600974 : Int) * 549755813888 = (64939800487 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P03AtanValue.hi))) = q11EdgeS005G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P03.l.lo = N3.frac (75048740021) (274877906944) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (75048740021 : Int) * 274877906944 = (75048740021 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.lo) = q11EdgeS005G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P03.l.hi = N3.frac (300194960085) (1099511627776) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (300194960085 : Int) * 1099511627776 = (300194960085 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P03LogValue.hi) = q11EdgeS005G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P03.a.lo = N3.frac (144556772519) (274877906944) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (144556772519 : Int) * 274877906944 = (144556772519 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P03AtanValue.lo = q11EdgeS005G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P03.a.hi = N3.frac (289113545039) (549755813888) := by simp only [q11EdgeS005G005082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (289113545039 : Int) * 549755813888 = (289113545039 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P03AtanValue.hi = q11EdgeS005G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P03_exact : edge (q11EdgeS005G005082X - pinnedEdge 3) q11EdgeS005G005082Y = q11EdgeS005G005082P03 := by
  rw [q11EdgeS005G005082P03U_exact]
  exact q11EdgeS005G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
