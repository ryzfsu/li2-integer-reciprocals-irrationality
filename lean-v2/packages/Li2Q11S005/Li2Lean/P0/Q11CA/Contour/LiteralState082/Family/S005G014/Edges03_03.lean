/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G014.Coordinates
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

def q11EdgeS005G014082P03U : Rat := ((5812299312080639031 : Rat) / 56916014496800001250)
def q11EdgeS005G014082P03LogArgument : Rat := ((3862873516607058510242594952247320618961 : Rat) / 3239432706199947899500276242000001562500)
def q11EdgeS005G014082P03AtanArgument : Rat := ((5812299312080639031 : Rat) / 61879646842187500000)
theorem q11EdgeS005G014082P03U_exact : q11EdgeS005G014082X - pinnedEdge 3 = q11EdgeS005G014082P03U := by
  have hBridge1 : q11EdgeS005G014082X = N3.frac (165539233490322559249) (227664057987200005000) := by simp only [q11EdgeS005G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (227664057987200005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((165539233490322559249 : Int) * 32 - (20 : Int) * 227664057987200005000) * (56916014496800001250 : Int) = (5812299312080639031 : Int) * 227664057987200005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082X - pinnedEdge 3) = N3.frac (5812299312080639031) (56916014496800001250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G014082P03U = N3.frac (5812299312080639031) (56916014496800001250) := by simp only [q11EdgeS005G014082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5812299312080639031 : Int) * 56916014496800001250 = (5812299312080639031 : Int) * 56916014496800001250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G014082X - pinnedEdge 3) = q11EdgeS005G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G014082P03LogArgument_exact : q11EdgeS005G014082P03U ^ 2 + q11EdgeS005G014082Y ^ 2 = q11EdgeS005G014082P03LogArgument := by
  have hBridge1 : q11EdgeS005G014082P03U = N3.frac (5812299312080639031) (56916014496800001250) := by simp only [q11EdgeS005G014082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5812299312080639031 : Int) * (5812299312080639031 : Int) * (3239432706199947899500276242000001562500 : Int) = (33782823293213069712809795997320618961 : Int) * 56916014496800001250 * 56916014496800001250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03U * q11EdgeS005G014082P03U) = N3.frac (33782823293213069712809795997320618961) (3239432706199947899500276242000001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03U ^ 2) = (q11EdgeS005G014082P03U * q11EdgeS005G014082P03U) := pow_two q11EdgeS005G014082P03U
  have hBridge8 : (q11EdgeS005G014082P03U ^ 2) = N3.frac (33782823293213069712809795997320618961) (3239432706199947899500276242000001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49503717473750000 : Int) * (49503717473750000 : Int) * (2073236931967966655680176794880001 : Int) = (2450618043720861081939062500000000 : Int) * 45532811597440001 * 45532811597440001 := by decide +kernel
  have hBridge14 : (q11EdgeS005G014082Y * q11EdgeS005G014082Y) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G014082Y ^ 2) = (q11EdgeS005G014082Y * q11EdgeS005G014082Y) := pow_two q11EdgeS005G014082Y
  have hBridge16 : (q11EdgeS005G014082Y ^ 2) = N3.frac (2450618043720861081939062500000000) (2073236931967966655680176794880001) := hBridge15.trans hBridge14
  have hInt17 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2073236931967966655680176794880001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((33782823293213069712809795997320618961 : Int) * 2073236931967966655680176794880001 + (2450618043720861081939062500000000 : Int) * 3239432706199947899500276242000001562500) * (3239432706199947899500276242000001562500 : Int) = (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 * 2073236931967966655680176794880001 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G014082P03U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G014082P03LogArgument = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := by simp only [q11EdgeS005G014082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 = (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G014082P03U ^ 2) + (q11EdgeS005G014082Y ^ 2)) = q11EdgeS005G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G014082P03AtanArgument_exact : q11EdgeS005G014082P03U / q11EdgeS005G014082Y = q11EdgeS005G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G014082P03U = N3.frac (5812299312080639031) (56916014496800001250) := by simp only [q11EdgeS005G014082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (49503717473750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5812299312080639031 : Int) * 45532811597440001 * (61879646842187500000 : Int) = (5812299312080639031 : Int) * 56916014496800001250 * (49503717473750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03U / q11EdgeS005G014082Y) = N3.frac (5812299312080639031) (61879646842187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G014082P03AtanArgument = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5812299312080639031 : Int) * 61879646842187500000 = (5812299312080639031 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P03U / q11EdgeS005G014082Y) = q11EdgeS005G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G014082P03LogK : Int := 0
def q11EdgeS005G014082P03LogDown : Rat := ((1311116708801 : Rat) / 1099511627776)
def q11EdgeS005G014082P03LogUp : Rat := ((655558354401 : Rat) / 549755813888)
def q11EdgeS005G014082P03LogY : Rat := ((211605081025 : Rat) / 2410628336577)
theorem q11EdgeS005G014082P03LogK_exact : logRed q11EdgeS005G014082P03LogArgument = q11EdgeS005G014082P03LogK := by
  have hBridge1 : q11EdgeS005G014082P03LogArgument = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := by simp only [q11EdgeS005G014082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3239432706199947899500276242000001562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-806109769678721126406475578077055188359 : Int) * 3862873516607058510242594952247320618961 + (961248577508789228680436018893909186766 : Int) * 3239432706199947899500276242000001562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G014082P03LogArgument.num = (3862873516607058510242594952247320618961 : Int) ∧ q11EdgeS005G014082P03LogArgument.den = (3239432706199947899500276242000001562500 : Nat) := N3.canonical hInt2 (-806109769678721126406475578077055188359) (961248577508789228680436018893909186766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3862873516607058510242594952247320618961 := by decide +kernel
  have hInt6 : (3862873516607058510242594952247320618961 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3862873516607058510242594952247320618961 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 3239432706199947899500276242000001562500 := by decide +kernel
  have hInt9 : (3239432706199947899500276242000001562500 : Nat) < 2 ^ (131 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3239432706199947899500276242000001562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3862873516607058510242594952247320618961 : Int) * 1 * (3239432706199947899500276242000001562500 : Int) = (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P03LogArgument / pow2z (0 : Int)) = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3239432706199947899500276242000001562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3862873516607058510242594952247320618961 : Int) * 3 ≤ (4 : Int) * 3239432706199947899500276242000001562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G014082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3239432706199947899500276242000001562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3239432706199947899500276242000001562500 ≤ (3862873516607058510242594952247320618961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G014082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 131 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G014082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3862873516607058510242594952247320618961 : Int) - (Nat.log2 3239432706199947899500276242000001562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G014082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G014082P03LogDown_exact : rdn (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK) = q11EdgeS005G014082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogArgument = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := by simp only [q11EdgeS005G014082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3862873516607058510242594952247320618961 : Int) * 1 * (3239432706199947899500276242000001562500 : Int) = (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK) = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3239432706199947899500276242000001562500 : Nat) := by decide +kernel
  have hInt17 : (1311116708801 : Int) * 3239432706199947899500276242000001562500 ≤ (3862873516607058510242594952247320618961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3862873516607058510242594952247320618961 : Int) * 1099511627776 < ((1311116708801 : Int)+1) * 3239432706199947899500276242000001562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK)) = N3.frac (1311116708801) 1099511627776 := root129_rdn_cert (1311116708801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P03LogDown = N3.frac (1311116708801) (1099511627776) := by simp only [q11EdgeS005G014082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1311116708801 : Int) * 1099511627776 = (1311116708801 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK)) = q11EdgeS005G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P03LogUp_exact : rup (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK) = q11EdgeS005G014082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G014082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G014082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogArgument = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := by simp only [q11EdgeS005G014082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3239432706199947899500276242000001562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3862873516607058510242594952247320618961 : Int) * 1 * (3239432706199947899500276242000001562500 : Int) = (3862873516607058510242594952247320618961 : Int) * 3239432706199947899500276242000001562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK) = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3239432706199947899500276242000001562500 : Nat) := by decide +kernel
  have hInt17 : ((1311116708802 : Int)-1) * 3239432706199947899500276242000001562500 < (3862873516607058510242594952247320618961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3862873516607058510242594952247320618961 : Int) * 1099511627776 ≤ (1311116708802 : Int) * 3239432706199947899500276242000001562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK)) = N3.frac (1311116708802) 1099511627776 := root129_rup_cert (1311116708802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G014082P03LogUp = N3.frac (655558354401) (549755813888) := by simp only [q11EdgeS005G014082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1311116708802 : Int) * 549755813888 = (655558354401 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G014082P03LogArgument / pow2z q11EdgeS005G014082P03LogK)) = q11EdgeS005G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G014082P03LogY_exact : logCoordinate q11EdgeS005G014082P03LogDown = q11EdgeS005G014082P03LogY := by
  have hBridge1 : q11EdgeS005G014082P03LogDown = N3.frac (1311116708801) (1099511627776) := by simp only [q11EdgeS005G014082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1311116708801 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (211605081025 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G014082P03LogDown - (1 : Rat)) = N3.frac (211605081025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1311116708801 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2410628336577 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G014082P03LogDown + (1 : Rat)) = N3.frac (2410628336577) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (211605081025 : Int) * 1099511627776 * (2410628336577 : Int) = (211605081025 : Int) * 1099511627776 * (2410628336577 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G014082P03LogDown - (1 : Rat)) / (q11EdgeS005G014082P03LogDown + (1 : Rat))) = N3.frac (211605081025) (2410628336577) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G014082P03LogDown = ((q11EdgeS005G014082P03LogDown - (1 : Rat)) / (q11EdgeS005G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G014082P03LogDown = N3.frac (211605081025) (2410628336577) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (211605081025 : Int) * 2410628336577 = (211605081025 : Int) * 2410628336577 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G014082P03LogDown = q11EdgeS005G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G014082P03LogH0 : Rat := ((511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348 : Rat) / 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973)
def q11EdgeS005G014082P03LogH1 : Rat := ((29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479 : Rat) / 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437)
def q11EdgeS005G014082P03LogH2 : Rat := ((15193937196274535120734838889483602774577524445047582009815251289073439429728 : Rat) / 75551357731848510193887487593009173546757013127363526922598498737106118539265)
def q11EdgeS005G014082P03LogH3 : Rat := ((373701637816346259415378985040296930383461511888951 : Rat) / 2600229939120983446885376658838558591230671427470157)
def q11EdgeS005G014082P03LogH4 : Rat := ((7147267682336478365811316 : Rat) / 63922418748187933956846219)
def q11EdgeS005G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P03LogP1 : Rat := ((44776710315596815050625 : Rat) / 5811128977107993996076929)
def q11EdgeS005G014082P03LogP2 : Rat := ((2004953786686874228492291557598402521312890625 : Rat) / 33769219988584200608900995569331929756242486071041)
def q11EdgeS005G014082P03LogP3 : Rat := ((89775234902637057537740770578804441606963267695080777334824462890625 : Rat) / 196237292809996130373733734007816035186381852278866303695061035680795113089)
def q11EdgeS005G014082P03LogP4 : Rat := ((4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625 : Rat) / 1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681)
def q11EdgeS005G014082P03LogP5 : Rat := ((179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625 : Rat) / 6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649)
def q11EdgeS005G014082P03LogP6 : Rat := ((8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625 : Rat) / 38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921)
theorem q11EdgeS005G014082P03LogH6_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 6 0 = q11EdgeS005G014082P03LogH6 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G014082P03LogH5_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 5 1 = q11EdgeS005G014082P03LogH5 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5811128977107993996076929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH6)) = q11EdgeS005G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 5 0 q11EdgeS005G014082P03LogH6 q11EdgeS005G014082P03LogH5 q11EdgeS005G014082P03LogH6_exact hBridge32
theorem q11EdgeS005G014082P03LogH4_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 4 2 = q11EdgeS005G014082P03LogH4 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH4 = N3.frac (7147267682336478365811316) (63922418748187933956846219) := by simp only [q11EdgeS005G014082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (1 : Int) * (63922418748187933956846219 : Int) = (44776710315596815050625 : Int) * 5811128977107993996076929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH5) = N3.frac (44776710315596815050625) (63922418748187933956846219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63922418748187933956846219 + (44776710315596815050625 : Int) * 9) * (63922418748187933956846219 : Int) = (7147267682336478365811316 : Int) * 9 * 63922418748187933956846219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH5)) = N3.frac (7147267682336478365811316) (63922418748187933956846219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7147267682336478365811316 : Int) * 63922418748187933956846219 = (7147267682336478365811316 : Int) * 63922418748187933956846219 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH5)) = q11EdgeS005G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 4 1 q11EdgeS005G014082P03LogH5 q11EdgeS005G014082P03LogH4 q11EdgeS005G014082P03LogH5_exact hBridge32
theorem q11EdgeS005G014082P03LogH3_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 3 3 = q11EdgeS005G014082P03LogH3 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH3 = N3.frac (373701637816346259415378985040296930383461511888951) (2600229939120983446885376658838558591230671427470157) := by simp only [q11EdgeS005G014082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH4 = N3.frac (7147267682336478365811316) (63922418748187933956846219) := by simp only [q11EdgeS005G014082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63922418748187933956846219 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (371461419874426206697910951262651227318667346781451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (7147267682336478365811316 : Int) * (371461419874426206697910951262651227318667346781451 : Int) = (320031134560007531066861968235100437827737872500 : Int) * 5811128977107993996076929 * 63922418748187933956846219 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH4) = N3.frac (320031134560007531066861968235100437827737872500) (371461419874426206697910951262651227318667346781451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (371461419874426206697910951262651227318667346781451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2600229939120983446885376658838558591230671427470157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 371461419874426206697910951262651227318667346781451 + (320031134560007531066861968235100437827737872500 : Int) * 7) * (2600229939120983446885376658838558591230671427470157 : Int) = (373701637816346259415378985040296930383461511888951 : Int) * 7 * 371461419874426206697910951262651227318667346781451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH4)) = N3.frac (373701637816346259415378985040296930383461511888951) (2600229939120983446885376658838558591230671427470157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2600229939120983446885376658838558591230671427470157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2600229939120983446885376658838558591230671427470157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (373701637816346259415378985040296930383461511888951 : Int) * 2600229939120983446885376658838558591230671427470157 = (373701637816346259415378985040296930383461511888951 : Int) * 2600229939120983446885376658838558591230671427470157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH4)) = q11EdgeS005G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 3 2 q11EdgeS005G014082P03LogH4 q11EdgeS005G014082P03LogH3 q11EdgeS005G014082P03LogH4_exact hBridge32
theorem q11EdgeS005G014082P03LogH2_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 2 4 = q11EdgeS005G014082P03LogH2 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH2 = N3.frac (15193937196274535120734838889483602774577524445047582009815251289073439429728) (75551357731848510193887487593009173546757013127363526922598498737106118539265) := by simp only [q11EdgeS005G014082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH3 = N3.frac (373701637816346259415378985040296930383461511888951) (2600229939120983446885376658838558591230671427470157) := by simp only [q11EdgeS005G014082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2600229939120983446885376658838558591230671427470157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15110271546369702038777497518601834709351402625472705384519699747421223707853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (373701637816346259415378985040296930383461511888951 : Int) * (15110271546369702038777497518601834709351402625472705384519699747421223707853 : Int) = (16733129980966616391468274176353613045224363914975325059110308330443144375 : Int) * 5811128977107993996076929 * 2600229939120983446885376658838558591230671427470157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH3) = N3.frac (16733129980966616391468274176353613045224363914975325059110308330443144375) (15110271546369702038777497518601834709351402625472705384519699747421223707853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15110271546369702038777497518601834709351402625472705384519699747421223707853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75551357731848510193887487593009173546757013127363526922598498737106118539265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15110271546369702038777497518601834709351402625472705384519699747421223707853 + (16733129980966616391468274176353613045224363914975325059110308330443144375 : Int) * 5) * (75551357731848510193887487593009173546757013127363526922598498737106118539265 : Int) = (15193937196274535120734838889483602774577524445047582009815251289073439429728 : Int) * 5 * 15110271546369702038777497518601834709351402625472705384519699747421223707853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH3)) = N3.frac (15193937196274535120734838889483602774577524445047582009815251289073439429728) (75551357731848510193887487593009173546757013127363526922598498737106118539265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75551357731848510193887487593009173546757013127363526922598498737106118539265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75551357731848510193887487593009173546757013127363526922598498737106118539265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15193937196274535120734838889483602774577524445047582009815251289073439429728 : Int) * 75551357731848510193887487593009173546757013127363526922598498737106118539265 = (15193937196274535120734838889483602774577524445047582009815251289073439429728 : Int) * 75551357731848510193887487593009173546757013127363526922598498737106118539265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH3)) = q11EdgeS005G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 2 3 q11EdgeS005G014082P03LogH3 q11EdgeS005G014082P03LogH2 q11EdgeS005G014082P03LogH3_exact hBridge32
theorem q11EdgeS005G014082P03LogH1_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 1 5 = q11EdgeS005G014082P03LogH1 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH1 = N3.frac (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479) (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437) := by simp only [q11EdgeS005G014082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH2 = N3.frac (15193937196274535120734838889483602774577524445047582009815251289073439429728) (75551357731848510193887487593009173546757013127363526922598498737106118539265) := by simp only [q11EdgeS005G014082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (75551357731848510193887487593009173546757013127363526922598498737106118539265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (15193937196274535120734838889483602774577524445047582009815251289073439429728 : Int) * (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) = (136066904878191225341885017624416656947763286751148718351872248265498690110122983301383197489996000 : Int) * 5811128977107993996076929 * 75551357731848510193887487593009173546757013127363526922598498737106118539265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH2) = N3.frac (136066904878191225341885017624416656947763286751148718351872248265498690110122983301383197489996000) (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 + (136066904878191225341885017624416656947763286751148718351872248265498690110122983301383197489996000 : Int) * 3) * (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) = (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479 : Int) * 3 * 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH2)) = N3.frac (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479) (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479 : Int) * 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 = (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479 : Int) * 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH2)) = q11EdgeS005G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 1 4 q11EdgeS005G014082P03LogH2 q11EdgeS005G014082P03LogH1 q11EdgeS005G014082P03LogH2_exact hBridge32
theorem q11EdgeS005G014082P03LogH0_exact : hsum (q11EdgeS005G014082P03LogY ^ 2) 0 6 = q11EdgeS005G014082P03LogH0 := by
  have hBridge1 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge6 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge8 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G014082P03LogH0 = N3.frac (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348) (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973) := by simp only [q11EdgeS005G014082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G014082P03LogH1 = N3.frac (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479) (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437) := by simp only [q11EdgeS005G014082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (44776710315596815050625 : Int) * (29405312516571322318173843345017857298591536367511546605902451356785179617601414777191832987226470479 : Int) * (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) = (1316673160294107269555585903150799309434549333284039833308488465844022415852892371523207481354222130837690401842264452999375 : Int) * 5811128977107993996076929 * 87807736835079393278495874982180321924931319242281193662651737325559042782473875381671349369209423437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH1) = N3.frac (1316673160294107269555585903150799309434549333284039833308488465844022415852892371523207481354222130837690401842264452999375) (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 + (1316673160294107269555585903150799309434549333284039833308488465844022415852892371523207481354222130837690401842264452999375 : Int) * 1) * (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) = (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348 : Int) * 1 * 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH1)) = N3.frac (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348) (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348 : Int) * 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 = (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348 : Int) * 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G014082P03LogY ^ 2) * q11EdgeS005G014082P03LogH1)) = q11EdgeS005G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 0 5 q11EdgeS005G014082P03LogH1 q11EdgeS005G014082P03LogH0 q11EdgeS005G014082P03LogH1_exact hBridge32
theorem q11EdgeS005G014082P03LogP0_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P03LogP0 := by
  have hBridge1 : q11EdgeS005G014082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G014082P03LogP1_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P03LogP1 := by
  have hBridge1 : q11EdgeS005G014082P03LogP1 = N3.frac (44776710315596815050625) (5811128977107993996076929) := by simp only [q11EdgeS005G014082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (44776710315596815050625 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 1 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP0 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44776710315596815050625 : Int) * 5811128977107993996076929 = (44776710315596815050625 : Int) * 5811128977107993996076929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP0 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 0 q11EdgeS005G014082P03LogP0 q11EdgeS005G014082P03LogP1 q11EdgeS005G014082P03LogP0_exact hBridge19
theorem q11EdgeS005G014082P03LogP2_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P03LogP2 := by
  have hBridge1 : q11EdgeS005G014082P03LogP2 = N3.frac (2004953786686874228492291557598402521312890625) (33769219988584200608900995569331929756242486071041) := by simp only [q11EdgeS005G014082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP1 = N3.frac (44776710315596815050625) (5811128977107993996076929) := by simp only [q11EdgeS005G014082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33769219988584200608900995569331929756242486071041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44776710315596815050625 : Int) * (44776710315596815050625 : Int) * (33769219988584200608900995569331929756242486071041 : Int) = (2004953786686874228492291557598402521312890625 : Int) * 5811128977107993996076929 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP1 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (2004953786686874228492291557598402521312890625) (33769219988584200608900995569331929756242486071041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33769219988584200608900995569331929756242486071041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33769219988584200608900995569331929756242486071041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2004953786686874228492291557598402521312890625 : Int) * 33769219988584200608900995569331929756242486071041 = (2004953786686874228492291557598402521312890625 : Int) * 33769219988584200608900995569331929756242486071041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP1 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 1 q11EdgeS005G014082P03LogP1 q11EdgeS005G014082P03LogP2 q11EdgeS005G014082P03LogP1_exact hBridge19
theorem q11EdgeS005G014082P03LogP3_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P03LogP3 := by
  have hBridge1 : q11EdgeS005G014082P03LogP3 = N3.frac (89775234902637057537740770578804441606963267695080777334824462890625) (196237292809996130373733734007816035186381852278866303695061035680795113089) := by simp only [q11EdgeS005G014082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP2 = N3.frac (2004953786686874228492291557598402521312890625) (33769219988584200608900995569331929756242486071041) := by simp only [q11EdgeS005G014082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (33769219988584200608900995569331929756242486071041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (196237292809996130373733734007816035186381852278866303695061035680795113089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2004953786686874228492291557598402521312890625 : Int) * (44776710315596815050625 : Int) * (196237292809996130373733734007816035186381852278866303695061035680795113089 : Int) = (89775234902637057537740770578804441606963267695080777334824462890625 : Int) * 33769219988584200608900995569331929756242486071041 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP2 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (89775234902637057537740770578804441606963267695080777334824462890625) (196237292809996130373733734007816035186381852278866303695061035680795113089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (196237292809996130373733734007816035186381852278866303695061035680795113089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (196237292809996130373733734007816035186381852278866303695061035680795113089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89775234902637057537740770578804441606963267695080777334824462890625 : Int) * 196237292809996130373733734007816035186381852278866303695061035680795113089 = (89775234902637057537740770578804441606963267695080777334824462890625 : Int) * 196237292809996130373733734007816035186381852278866303695061035680795113089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP2 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 2 q11EdgeS005G014082P03LogP2 q11EdgeS005G014082P03LogP3 q11EdgeS005G014082P03LogP2_exact hBridge19
theorem q11EdgeS005G014082P03LogP4_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P03LogP4 := by
  have hBridge1 : q11EdgeS005G014082P03LogP4 = N3.frac (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625) (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681) := by simp only [q11EdgeS005G014082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP3 = N3.frac (89775234902637057537740770578804441606963267695080777334824462890625) (196237292809996130373733734007816035186381852278866303695061035680795113089) := by simp only [q11EdgeS005G014082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (196237292809996130373733734007816035186381852278866303695061035680795113089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89775234902637057537740770578804441606963267695080777334824462890625 : Int) * (44776710315596815050625 : Int) * (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 : Int) = (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625 : Int) * 196237292809996130373733734007816035186381852278866303695061035680795113089 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP3 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625) (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625 : Int) * 1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 = (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625 : Int) * 1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP3 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 3 q11EdgeS005G014082P03LogP3 q11EdgeS005G014082P03LogP4 q11EdgeS005G014082P03LogP3_exact hBridge19
theorem q11EdgeS005G014082P03LogP5_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P03LogP5 := by
  have hBridge1 : q11EdgeS005G014082P03LogP5 = N3.frac (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625) (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649) := by simp only [q11EdgeS005G014082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP4 = N3.frac (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625) (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681) := by simp only [q11EdgeS005G014082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4019839686750035966314694266212389156711443007798064356208407797417530768692431793212890625 : Int) * (44776710315596815050625 : Int) * (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 : Int) = (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625 : Int) * 1140360218637394717902543830937406778245861288860794722891581004228039516655504875086640900898823681 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP4 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625) (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625 : Int) * 6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 = (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625 : Int) * 6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP4 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 4 q11EdgeS005G014082P03LogP4 q11EdgeS005G014082P03LogP5 q11EdgeS005G014082P03LogP4_exact hBridge19
theorem q11EdgeS005G014082P03LogP6_exact : (q11EdgeS005G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P03LogP6 := by
  have hBridge1 : q11EdgeS005G014082P03LogP6 = N3.frac (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625) (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921) := by simp only [q11EdgeS005G014082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G014082P03LogP5 = N3.frac (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625) (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649) := by simp only [q11EdgeS005G014082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge8 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge10 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge9.trans hBridge8
  have hInt11 : (6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (179995197168745805105656270142940316587286365867371154612886651760879509265006678107569255485125007724761962890625 : Int) * (44776710315596815050625 : Int) * (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 : Int) = (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625 : Int) * 6626780310864971957968025819848098187422341544251971730533414975963866535779483823904539703641418169513548495875864882955649 * 5811128977107993996076929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G014082P03LogP5 * (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625) (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625 : Int) * 38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 = (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625 : Int) * 38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G014082P03LogP5 * (q11EdgeS005G014082P03LogY ^ 2)) = q11EdgeS005G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03LogY ^ 2) 5 q11EdgeS005G014082P03LogP5 q11EdgeS005G014082P03LogP6 q11EdgeS005G014082P03LogP5_exact hBridge19
def q11EdgeS005G014082P03LogPositive : QI := ⟨((24191058609 : Rat) / 137438953472), ((96764234437 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P03LogPositive_exact : logPos q11EdgeS005G014082P03LogArgument q11EdgeS005G014082P03LogK = q11EdgeS005G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G014082P03LogArgument q11EdgeS005G014082P03LogK q11EdgeS005G014082P03LogDown q11EdgeS005G014082P03LogUp q11EdgeS005G014082P03LogY q11EdgeS005G014082P03LogH0 q11EdgeS005G014082P03LogP6 q11EdgeS005G014082P03LogPositive
    q11EdgeS005G014082P03LogDown_exact q11EdgeS005G014082P03LogUp_exact q11EdgeS005G014082P03LogY_exact q11EdgeS005G014082P03LogH0_exact q11EdgeS005G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03LogDown = N3.frac (1311116708801) (1099511627776) := by simp only [q11EdgeS005G014082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P03LogUp = N3.frac (655558354401) (549755813888) := by simp only [q11EdgeS005G014082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P03LogY = N3.frac (211605081025) (2410628336577) := by simp only [q11EdgeS005G014082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G014082P03LogH0 = N3.frac (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348) (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973) := by simp only [q11EdgeS005G014082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G014082P03LogP6 = N3.frac (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625) (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921) := by simp only [q11EdgeS005G014082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1311116708801 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2410628336577 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2410628336577 ≤ (211605081025 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G014082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (211605081025 : Int) * (511578757096896948033093574031454359740954848240685863084381441615061745670873146812172764661743421183380924584283860440584348 : Int) * (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) = (108252664346157672464617980114332735691574248672836910759542591364961447553063055213686538322546473357270021930096800730129643156886796700 : Int) * 2410628336577 * 510262083936602840763537988128303560431520298907401823251072953149217723255020254440649557180389199052543234182441595987584973 := by decide +kernel
  have hBridge21 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0) = N3.frac (108252664346157672464617980114332735691574248672836910759542591364961447553063055213686538322546473357270021930096800730129643156886796700) (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (108252664346157672464617980114332735691574248672836910759542591364961447553063055213686538322546473357270021930096800730129643156886796700 : Int) * (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) = (216505328692315344929235960228665471383148497345673821519085182729922895106126110427373076645092946714540043860193601460259286313773593400 : Int) * 1 * 1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) = N3.frac (216505328692315344929235960228665471383148497345673821519085182729922895106126110427373076645092946714540043860193601460259286313773593400) (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (92831067625869850259906218535100582727468357937883485936259020369999298007485874792944573397890702200729767982870718313529513282832823904795703570176381946804417 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (211605081025 : Int) * (8059592801823662929797940660495710828502518617422776740364808959503141085326618641879601078793399286861852105104002981245517730712890625 : Int) * (92831067625869850259906218535100582727468357937883485936259020369999298007485874792944573397890702200729767982870718313529513282832823904795703570176381946804417 : Int) = (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 2410628336577 * 38509075089396158966134643001906907691542240379548750661188358004306481959067552710689863675369429018460524492573207552852217250646760235864299121921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) = N3.frac (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625) (92831067625869850259906218535100582727468357937883485936259020369999298007485874792944573397890702200729767982870718313529513282832823904795703570176381946804417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2410628336577 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (211605081025 : Int) * (211605081025 : Int) * (5811128977107993996076929 : Int) = (44776710315596815050625 : Int) * 2410628336577 * 2410628336577 := by decide +kernel
  have hBridge36 : (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) = N3.frac (44776710315596815050625) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G014082P03LogY ^ 2) = (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogY) := pow_two q11EdgeS005G014082P03LogY
  have hBridge38 : (q11EdgeS005G014082P03LogY ^ 2) = N3.frac (44776710315596815050625) (5811128977107993996076929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5811128977107993996076929 - (44776710315596815050625 : Int) * 1) * (5811128977107993996076929 : Int) = (5766352266792397181026304 : Int) * 1 * 5811128977107993996076929 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2)) = N3.frac (5766352266792397181026304) (5811128977107993996076929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (92831067625869850259906218535100582727468357937883485936259020369999298007485874792944573397890702200729767982870718313529513282832823904795703570176381946804417 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5811128977107993996076929 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (92115772914679359928947797502488373004771338816744923575165256289853368111215568634022444588006168002077887781048512624059172537483083998722789510581235107233792 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5766352266792397181026304 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 5811128977107993996076929 * (92115772914679359928947797502488373004771338816744923575165256289853368111215568634022444588006168002077887781048512624059172537483083998722789510581235107233792 : Int) = (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 92831067625869850259906218535100582727468357937883485936259020369999298007485874792944573397890702200729767982870718313529513282832823904795703570176381946804417 * (5766352266792397181026304 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))) = N3.frac (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625) (92115772914679359928947797502488373004771338816744923575165256289853368111215568634022444588006168002077887781048512624059172537483083998722789510581235107233792) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (92115772914679359928947797502488373004771338816744923575165256289853368111215568634022444588006168002077887781048512624059172537483083998722789510581235107233792 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * (46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 : Int) = (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 1 * 92115772914679359928947797502488373004771338816744923575165256289853368111215568634022444588006168002077887781048512624059172537483083998722789510581235107233792 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2)))) = N3.frac (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625) (46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G014082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G014082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((655558354401 : Int) * 1099511627776 - (1311116708801 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1311116708801 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1311116708801 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1311116708801 : Int) = (1 : Int) * 1099511627776 * (1311116708801 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) / q11EdgeS005G014082P03LogDown) = N3.frac (1) (1311116708801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((216505328692315344929235960228665471383148497345673821519085182729922895106126110427373076645092946714540043860193601460259286313773593400 : Int) * 46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 - (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421) * (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Int) = (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225 : Int) * 1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 * 46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) = N3.frac (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225) (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G014082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225 : Int) * 1 + (0 : Int) * 1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664) * (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Int) = (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225 : Int) * 1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogK : Rat) * L2.lo)) = N3.frac (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225) (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((216505328692315344929235960228665471383148497345673821519085182729922895106126110427373076645092946714540043860193601460259286313773593400 : Int) * 46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 + (1705450787858402962022182120342336906530245331456317648825380787934308113102545576304208444572754665331579432682099366898299334825575351715087890625 : Int) * 1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421) * (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) = (624222996438914128786782817410147158657375234690612370277430467695517450768565646935023839262295455773009825573542545774256558555259479953766260076880914767974925 : Int) * 1230052238618406457954100388915081585535942374474359887736670955280573773879056605926706339597153261237489641038594951076005041006431457421 * 46057886457339679964473898751244186502385669408372461787582628144926684055607784317011222294003084001038943890524256312029586268741541999361394755290617553616896 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) = N3.frac (624222996438914128786782817410147158657375234690612370277430467695517450768565646935023839262295455773009825573542545774256558555259479953766260076880914767974925) (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1311116708801 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((624222996438914128786782817410147158657375234690612370277430467695517450768565646935023839262295455773009825573542545774256558555259479953766260076880914767974925 : Int) * 1311116708801 + (1 : Int) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992) * (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) = (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317 : Int) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 * 1311116708801 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) / q11EdgeS005G014082P03LogDown)) = N3.frac (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317) (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G014082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317 : Int) * 1 + (0 : Int) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992) * (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Int) = (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317 : Int) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) / q11EdgeS005G014082P03LogDown)) + ((q11EdgeS005G014082P03LogK : Rat) * L2.hi)) = N3.frac (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317) (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 : Nat) := by decide +kernel
  have hInt113 : (193528468872 : Int) * 1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 ≤ (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (208074332146217163121817541117998580870280838269002237498795398259199447375741254495202015747848202557515207118360494180541171750919047285401040490905597077606225 : Int) * 1099511627776 < ((193528468872 : Int)+1) * 1182152419071718452421496734615267453561232181481559852547954122386451557427266464136621372212745822693332893190122578675426047564366244650275798719125850542833664 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogK : Rat) * L2.lo))) = N3.frac (193528468872) 1099511627776 := root129_rdn_cert (193528468872 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 : Nat) := by decide +kernel
  have hInt117 : ((193528468874 : Int)-1) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 < (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (624222996441619042265048491117947765499994706732109304232455343680599426173541336080841873019370893085811434826260504172925125487054506724430586238948786257826317 : Int) * 1099511627776 ≤ (193528468874 : Int) * 3546457257215155357264490203845802360683696544444679557643862367159354672281799392409864116638237468079998679570367736026278142693098733950827396157377551628500992 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) / q11EdgeS005G014082P03LogDown)) + ((q11EdgeS005G014082P03LogK : Rat) * L2.hi))) = N3.frac (193528468874) 1099511627776 := root129_rup_cert (193528468874 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G014082P03LogPositive.lo = N3.frac (24191058609) (137438953472) := by simp only [q11EdgeS005G014082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G014082P03LogPositive.hi = N3.frac (96764234437) (549755813888) := by simp only [q11EdgeS005G014082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (193528468872 : Int) * 137438953472 = (24191058609 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogK : Rat) * L2.lo))) = q11EdgeS005G014082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (193528468874 : Int) * 549755813888 = (96764234437 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G014082P03LogY * q11EdgeS005G014082P03LogP6) / ((1 : Rat) - (q11EdgeS005G014082P03LogY ^ 2))))) + ((q11EdgeS005G014082P03LogUp - q11EdgeS005G014082P03LogDown) / q11EdgeS005G014082P03LogDown)) + ((q11EdgeS005G014082P03LogK : Rat) * L2.hi))) = q11EdgeS005G014082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G014082P03LogValue : QI := ⟨((24191058609 : Rat) / 137438953472), ((96764234437 : Rat) / 549755813888)⟩
theorem q11EdgeS005G014082P03LogValue_exact : logI q11EdgeS005G014082P03LogArgument = q11EdgeS005G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G014082P03LogArgument q11EdgeS005G014082P03LogK q11EdgeS005G014082P03LogPositive q11EdgeS005G014082P03LogValue q11EdgeS005G014082P03LogK_exact q11EdgeS005G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03LogArgument = N3.frac (3862873516607058510242594952247320618961) (3239432706199947899500276242000001562500) := by simp only [q11EdgeS005G014082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3239432706199947899500276242000001562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3239432706199947899500276242000001562500 < (3862873516607058510242594952247320618961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P03LogPositive.lo = N3.frac (24191058609) (137438953472) := by simp only [q11EdgeS005G014082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G014082P03LogPositive.hi = N3.frac (96764234437) (549755813888) := by simp only [q11EdgeS005G014082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G014082P03LogValue.lo = N3.frac (24191058609) (137438953472) := by simp only [q11EdgeS005G014082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G014082P03LogValue.hi = N3.frac (96764234437) (549755813888) := by simp only [q11EdgeS005G014082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24191058609 : Int) * 137438953472 = (24191058609 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G014082P03LogPositive.lo = q11EdgeS005G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (96764234437 : Int) * 549755813888 = (96764234437 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G014082P03LogPositive.hi = q11EdgeS005G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G014082P03AtanMagnitude : Rat := ((5812299312080639031 : Rat) / 61879646842187500000)
def q11EdgeS005G014082P03AtanReduced : Rat := ((5812299312080639031 : Rat) / 61879646842187500000)
def q11EdgeS005G014082P03AtanRatio : Rat := ((5812299312080639031 : Rat) / 61879646842187500000)
def q11EdgeS005G014082P03AtanDown : Rat := ((51638066827 : Rat) / 549755813888)
def q11EdgeS005G014082P03AtanUp : Rat := ((103276133655 : Rat) / 1099511627776)
def q11EdgeS005G014082P03AtanIndex : Nat := 0
theorem q11EdgeS005G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G014082P03AtanArgument = q11EdgeS005G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G014082P03AtanArgument = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (61879646842187500000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 61879646842187500000 ≤ (5812299312080639031 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P03AtanMagnitude = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5812299312080639031 : Int) * 61879646842187500000 = (5812299312080639031 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P03AtanArgument = q11EdgeS005G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G014082P03AtanMagnitude = q11EdgeS005G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G014082P03AtanMagnitude = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (61879646842187500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5812299312080639031 : Int) * 1 ≤ (1 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G014082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G014082P03AtanReduced = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5812299312080639031 : Int) * 61879646842187500000 = (5812299312080639031 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G014082P03AtanMagnitude = q11EdgeS005G014082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G014082P03AtanIndex_exact : atIdx q11EdgeS005G014082P03AtanReduced = q11EdgeS005G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G014082P03AtanReduced = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (61879646842187500000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (5812299312080639031 : Int) * 8 < (1 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge13 : q11EdgeS005G014082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G014082P03AtanIndex]
theorem q11EdgeS005G014082P03AtanRatio_exact : (q11EdgeS005G014082P03AtanReduced - (q11EdgeS005G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G014082P03AtanReduced * ((q11EdgeS005G014082P03AtanIndex : Rat) / 4)) = q11EdgeS005G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G014082P03AtanReduced = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G014082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G014082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G014082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5812299312080639031 : Int) * 1 - (0 : Int) * 61879646842187500000) * (61879646842187500000 : Int) = (5812299312080639031 : Int) * 61879646842187500000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G014082P03AtanReduced - ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5812299312080639031) (61879646842187500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5812299312080639031 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 61879646842187500000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G014082P03AtanReduced * ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G014082P03AtanReduced * ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5812299312080639031 : Int) * 1 * (61879646842187500000 : Int) = (5812299312080639031 : Int) * 61879646842187500000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G014082P03AtanReduced - ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P03AtanReduced * ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5812299312080639031) (61879646842187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G014082P03AtanRatio = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (61879646842187500000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5812299312080639031 : Int) * 61879646842187500000 = (5812299312080639031 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G014082P03AtanReduced - ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G014082P03AtanReduced * ((q11EdgeS005G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G014082P03AtanDown_exact : rdn q11EdgeS005G014082P03AtanRatio = q11EdgeS005G014082P03AtanDown := by
  have hBridge1 : q11EdgeS005G014082P03AtanRatio = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61879646842187500000 : Nat) := by decide +kernel
  have hInt3 : (103276133654 : Int) * 61879646842187500000 ≤ (5812299312080639031 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5812299312080639031 : Int) * 1099511627776 < ((103276133654 : Int)+1) * 61879646842187500000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G014082P03AtanRatio) = N3.frac (103276133654) 1099511627776 := root129_rdn_cert (103276133654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103276133654 : Int) * 549755813888 = (51638066827 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G014082P03AtanRatio) = q11EdgeS005G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G014082P03AtanUp_exact : rup q11EdgeS005G014082P03AtanRatio = q11EdgeS005G014082P03AtanUp := by
  have hBridge1 : q11EdgeS005G014082P03AtanRatio = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61879646842187500000 : Nat) := by decide +kernel
  have hInt3 : ((103276133655 : Int)-1) * 61879646842187500000 < (5812299312080639031 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5812299312080639031 : Int) * 1099511627776 ≤ (103276133655 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G014082P03AtanRatio) = N3.frac (103276133655) 1099511627776 := root129_rup_cert (103276133655 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G014082P03AtanUp = N3.frac (103276133655) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103276133655 : Int) * 1099511627776 = (103276133655 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G014082P03AtanRatio) = q11EdgeS005G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G014082P03AtanH0 : Rat := ((8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G014082P03AtanH1 : Rat := ((9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G014082P03AtanH2 : Rat := ((19011896339450780826270947747935149494686649891917154494846010452999108237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G014082P03AtanH3 : Rat := ((8981435242155630340333115316715730077635983361295 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G014082P03AtanH4 : Rat := ((3300547594429562769810623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G014082P03AtanP1 : Rat := ((2666489945629717847929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G014082P03AtanP2 : Rat := ((7110168630144375644775979715810331169589041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G014082P03AtanP3 : Rat := ((18959193164011801643284843877323897308781906369151145429862946089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G014082P03AtanP4 : Rat := ((50554497949089147260865233032546343302850670228242124345158086009014173125584827299681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G014082P03AtanP5 : Rat := ((134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G014082P03AtanP6 : Rat := ((359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G014082P03AtanH6_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 6 0 = q11EdgeS005G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G014082P03AtanH5_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 5 1 = q11EdgeS005G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G014082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2666489945629717847929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH6)) = q11EdgeS005G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 5 0 q11EdgeS005G014082P03AtanH6 q11EdgeS005G014082P03AtanH5 q11EdgeS005G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e689746dc5d3beee : q11EdgeS005G014082P03AtanH4 = N3.frac (3300547594429562769810623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanH4_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 4 2 = q11EdgeS005G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH4 = N3.frac (3300547594429562769810623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e689746dc5d3beee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G014082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2666489945629717847929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2666489945629717847929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH5) = N3.frac (-2666489945629717847929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2666489945629717847929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300547594429562769810623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH5)) = N3.frac (3300547594429562769810623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300547594429562769810623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300547594429562769810623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH5)) = q11EdgeS005G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 4 1 q11EdgeS005G014082P03AtanH5 q11EdgeS005G014082P03AtanH4 q11EdgeS005G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e61062c78cb65e8 : q11EdgeS005G014082P03AtanH3 = N3.frac (8981435242155630340333115316715730077635983361295) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanH3_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 3 3 = q11EdgeS005G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH3 = N3.frac (8981435242155630340333115316715730077635983361295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e61062c78cb65e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH4 = N3.frac (3300547594429562769810623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e689746dc5d3beee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2666489945629717847929 : Int) * (3300547594429562769810623 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8800876975618780864597797959467300926442749767 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH4) = N3.frac (-8800876975618780864597797959467300926442749767) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8800876975618780864597797959467300926442749767 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8981435242155630340333115316715730077635983361295 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH4)) = N3.frac (8981435242155630340333115316715730077635983361295) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8981435242155630340333115316715730077635983361295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8981435242155630340333115316715730077635983361295 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH4)) = q11EdgeS005G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 3 2 q11EdgeS005G014082P03AtanH4 q11EdgeS005G014082P03AtanH3 q11EdgeS005G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_06ca3f6d46d43f77 : q11EdgeS005G014082P03AtanH2 = N3.frac (19011896339450780826270947747935149494686649891917154494846010452999108237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanH2_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 2 4 = q11EdgeS005G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH2 = N3.frac (19011896339450780826270947747935149494686649891917154494846010452999108237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06ca3f6d46d43f77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH3 = N3.frac (8981435242155630340333115316715730077635983361295) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e61062c78cb65e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2666489945629717847929 : Int) * (8981435242155630340333115316715730077635983361295 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23948906770532398499639100459353011901564835787831407212901339074508055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH3) = N3.frac (-23948906770532398499639100459353011901564835787831407212901339074508055) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23948906770532398499639100459353011901564835787831407212901339074508055 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19011896339450780826270947747935149494686649891917154494846010452999108237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH3)) = N3.frac (19011896339450780826270947747935149494686649891917154494846010452999108237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19011896339450780826270947747935149494686649891917154494846010452999108237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19011896339450780826270947747935149494686649891917154494846010452999108237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH3)) = q11EdgeS005G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 2 3 q11EdgeS005G014082P03AtanH3 q11EdgeS005G014082P03AtanH2 q11EdgeS005G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_98f36ba37ad5e79c : q11EdgeS005G014082P03AtanH1 = N3.frac (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanH1_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 1 5 = q11EdgeS005G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH1 = N3.frac (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98f36ba37ad5e79c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH2 = N3.frac (19011896339450780826270947747935149494686649891917154494846010452999108237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_06ca3f6d46d43f77
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2666489945629717847929 : Int) * (19011896339450780826270947747935149494686649891917154494846010452999108237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-50695030436499944343578452579227468281738714355781398223663192176738856032641213807759777291173 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH2) = N3.frac (-50695030436499944343578452579227468281738714355781398223663192176738856032641213807759777291173) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-50695030436499944343578452579227468281738714355781398223663192176738856032641213807759777291173 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH2)) = N3.frac (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH2)) = q11EdgeS005G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 1 4 q11EdgeS005G014082P03AtanH2 q11EdgeS005G014082P03AtanH1 q11EdgeS005G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_836ccafde1e865a4 : q11EdgeS005G014082P03AtanH0 = N3.frac (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanH0_exact : hsum (-q11EdgeS005G014082P03AtanDown ^ 2) 0 6 = q11EdgeS005G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge8 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (-2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G014082P03AtanH0 = N3.frac (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_836ccafde1e865a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G014082P03AtanH1 = N3.frac (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_98f36ba37ad5e79c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2666489945629717847929 : Int) * (9586277729284793591462085885802931486273432079870523091185840936864916547391733142741151200879707 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-25561713181151984334369010943980410612277199831350725777922179226464728180242856809648232547642835372172078063648076803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH1) = N3.frac (-25561713181151984334369010943980410612277199831350725777922179226464728180242856809648232547642835372172078063648076803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-25561713181151984334369010943980410612277199831350725777922179226464728180242856809648232547642835372172078063648076803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH1)) = N3.frac (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G014082P03AtanDown ^ 2)) * q11EdgeS005G014082P03AtanH1)) = q11EdgeS005G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G014082P03AtanDown ^ 2) 0 5 q11EdgeS005G014082P03AtanH1 q11EdgeS005G014082P03AtanH0 q11EdgeS005G014082P03AtanH1_exact hBridge33
theorem q11EdgeS005G014082P03AtanP0_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_00154ace0e1a1e4c : q11EdgeS005G014082P03AtanP1 = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP1_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP1 = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00154ace0e1a1e4c
  have hBridge2 : q11EdgeS005G014082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G014082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP0 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2666489945629717847929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2666489945629717847929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP0 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 0 q11EdgeS005G014082P03AtanP0 q11EdgeS005G014082P03AtanP1 q11EdgeS005G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cf6fb038ed0dcd8a : q11EdgeS005G014082P03AtanP2 = N3.frac (7110168630144375644775979715810331169589041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP2_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP2 = N3.frac (7110168630144375644775979715810331169589041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf6fb038ed0dcd8a
  have hBridge2 : q11EdgeS005G014082P03AtanP1 = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_00154ace0e1a1e4c
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2666489945629717847929 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7110168630144375644775979715810331169589041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP1 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (7110168630144375644775979715810331169589041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7110168630144375644775979715810331169589041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7110168630144375644775979715810331169589041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP1 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 1 q11EdgeS005G014082P03AtanP1 q11EdgeS005G014082P03AtanP2 q11EdgeS005G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d172f3b7b3ee538a : q11EdgeS005G014082P03AtanP3 = N3.frac (18959193164011801643284843877323897308781906369151145429862946089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP3_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP3 = N3.frac (18959193164011801643284843877323897308781906369151145429862946089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d172f3b7b3ee538a
  have hBridge2 : q11EdgeS005G014082P03AtanP2 = N3.frac (7110168630144375644775979715810331169589041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cf6fb038ed0dcd8a
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7110168630144375644775979715810331169589041 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18959193164011801643284843877323897308781906369151145429862946089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP2 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (18959193164011801643284843877323897308781906369151145429862946089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18959193164011801643284843877323897308781906369151145429862946089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18959193164011801643284843877323897308781906369151145429862946089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP2 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 2 q11EdgeS005G014082P03AtanP2 q11EdgeS005G014082P03AtanP3 q11EdgeS005G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac0fb22d97788785 : q11EdgeS005G014082P03AtanP4 = N3.frac (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP4_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP4 = N3.frac (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac0fb22d97788785
  have hBridge2 : q11EdgeS005G014082P03AtanP3 = N3.frac (18959193164011801643284843877323897308781906369151145429862946089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d172f3b7b3ee538a
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18959193164011801643284843877323897308781906369151145429862946089 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP3 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP3 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 3 q11EdgeS005G014082P03AtanP3 q11EdgeS005G014082P03AtanP4 q11EdgeS005G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75d370cce9953d3d : q11EdgeS005G014082P03AtanP5 = N3.frac (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP5_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP5 = N3.frac (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75d370cce9953d3d
  have hBridge2 : q11EdgeS005G014082P03AtanP4 = N3.frac (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ac0fb22d97788785
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50554497949089147260865233032546343302850670228242124345158086009014173125584827299681 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP4 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP4 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 4 q11EdgeS005G014082P03AtanP4 q11EdgeS005G014082P03AtanP5 q11EdgeS005G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d51ea569541e88f : q11EdgeS005G014082P03AtanP6 = N3.frac (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanP6_exact : (q11EdgeS005G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G014082P03AtanP6 = N3.frac (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d51ea569541e88f
  have hBridge2 : q11EdgeS005G014082P03AtanP5 = N3.frac (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_75d370cce9953d3d
  have hBridge3 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51638066827 : Int) * (51638066827 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2666489945629717847929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G014082P03AtanDown ^ 2) = (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanDown) := pow_two q11EdgeS005G014082P03AtanDown
  have hBridge10 : (q11EdgeS005G014082P03AtanDown ^ 2) = N3.frac (2666489945629717847929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134803060487604402731352897900248501871321567719748025538787647557857640314750253834663593104235247668210649 : Int) * (2666489945629717847929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G014082P03AtanP5 * (q11EdgeS005G014082P03AtanDown ^ 2)) = N3.frac (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G014082P03AtanP5 * (q11EdgeS005G014082P03AtanDown ^ 2)) = q11EdgeS005G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G014082P03AtanDown ^ 2) 5 q11EdgeS005G014082P03AtanP5 q11EdgeS005G014082P03AtanP6 q11EdgeS005G014082P03AtanP5_exact hBridge19
def q11EdgeS005G014082P03AtanSeries : QI := ⟨((1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Rat) / (45045 * 2 ^ 507)), ((1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G014082P03AtanShifted : QI := ⟨((1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Rat) / (45045 * 2 ^ 507)), ((1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G014082P03AtanPositive : QI := ⟨((1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Rat) / (45045 * 2 ^ 507)), ((1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G014082P03AtanValue : QI := ⟨((102974007459 : Rat) / 1099511627776), ((102974007461 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ea62dfff16f039db : q11EdgeS005G014082P03AtanSeries.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c656b8c10ef3cd29 : q11EdgeS005G014082P03AtanSeries.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanSeries_exact : atser q11EdgeS005G014082P03AtanRatio = q11EdgeS005G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G014082P03AtanRatio q11EdgeS005G014082P03AtanDown q11EdgeS005G014082P03AtanUp q11EdgeS005G014082P03AtanH0 q11EdgeS005G014082P03AtanP6 q11EdgeS005G014082P03AtanSeries
    q11EdgeS005G014082P03AtanDown_exact q11EdgeS005G014082P03AtanUp_exact q11EdgeS005G014082P03AtanH0_exact q11EdgeS005G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03AtanDown = N3.frac (51638066827) (549755813888) := by simp only [q11EdgeS005G014082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082P03AtanUp = N3.frac (103276133655) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G014082P03AtanH0 = N3.frac (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_836ccafde1e865a4
  have hBridge7 : q11EdgeS005G014082P03AtanP6 = N3.frac (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d51ea569541e88f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (51638066827 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G014082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (51638066827 : Int) * (8712227180931287725780630921663867386802205780787066727306291366099066531866978568377579452135636057133105745066791439357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (449882569380935655679025070275101386150958159939288264321950459260156719874866164388458236717882022586390104497816601923988283910239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) = N3.frac (449882569380935655679025070275101386150958159939288264321950459260156719874866164388458236717882022586390104497816601923988283910239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51638066827 : Int) * (359451005430311830165380096366317199641574793699059634940382632139663491776570832809082843509885462453153936437396230314520395921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) = N3.frac (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat)) = N3.frac (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((449882569380935655679025070275101386150958159939288264321950459260156719874866164388458236717882022586390104497816601923988283910239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) - ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat))) = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((449882569380935655679025070275101386150958159939288264321950459260156719874866164388458236717882022586390104497816601923988283910239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18561355039442782177528571878019587426971139644550779956109702519378101385650729617494464005742648745271762326672376842859087433023096212667 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1767592625237408781894650619717760925196573337802407345732398207232196942326104655780745299512558472074245995730517937474422377524781740628895295574721433363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) + ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat))) = N3.frac (1767592625237408781894650619717760925196573337802407345732398207232196942326104655780745299512558472074245995730517937474422377524781740628895295574721433363) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((103276133655 : Int) * 549755813888 - (51638066827 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G014082P03AtanUp - q11EdgeS005G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1767592625237408781894650619717760925196573337802407345732398207232196942326104655780745299512558472074245995730517937474422377524781740628895295574721433363 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) + ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P03AtanUp - q11EdgeS005G014082P03AtanDown)) = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G014082P03AtanSeries.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea62dfff16f039db
  have hBridge52 : q11EdgeS005G014082P03AtanSeries.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c656b8c10ef3cd29
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) - ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat))) = q11EdgeS005G014082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanH0) + ((q11EdgeS005G014082P03AtanDown * q11EdgeS005G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G014082P03AtanUp - q11EdgeS005G014082P03AtanDown)) = q11EdgeS005G014082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_440d928e975a1ba6 : q11EdgeS005G014082P03AtanShifted.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e1c143c52f267cf : q11EdgeS005G014082P03AtanShifted.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanShifted_exact : atanS q11EdgeS005G014082P03AtanReduced = q11EdgeS005G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G014082P03AtanReduced q11EdgeS005G014082P03AtanRatio q11EdgeS005G014082P03AtanIndex q11EdgeS005G014082P03AtanSeries q11EdgeS005G014082P03AtanShifted
    q11EdgeS005G014082P03AtanIndex_exact q11EdgeS005G014082P03AtanRatio_exact q11EdgeS005G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03AtanSeries.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ea62dfff16f039db
  have hBridge5 : q11EdgeS005G014082P03AtanSeries.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c656b8c10ef3cd29
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G014082P03AtanSeries.lo) = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G014082P03AtanSeries.hi) = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G014082P03AtanShifted.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_440d928e975a1ba6
  have hBridge17 : q11EdgeS005G014082P03AtanShifted.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e1c143c52f267cf
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G014082P03AtanSeries.lo) = q11EdgeS005G014082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G014082P03AtanSeries.hi) = q11EdgeS005G014082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G014082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32f2be80854b1016 : q11EdgeS005G014082P03AtanPositive.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f6e407b17e598f6 : q11EdgeS005G014082P03AtanPositive.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G014082P03AtanPositive_exact : atanP q11EdgeS005G014082P03AtanMagnitude = q11EdgeS005G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G014082P03AtanMagnitude q11EdgeS005G014082P03AtanReduced q11EdgeS005G014082P03AtanShifted q11EdgeS005G014082P03AtanPositive
    q11EdgeS005G014082P03AtanReduced_exact q11EdgeS005G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03AtanMagnitude = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (61879646842187500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5812299312080639031 : Int) * 1 ≤ (1 : Int) * 61879646842187500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G014082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P03AtanShifted.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_440d928e975a1ba6
  have hBridge10 : q11EdgeS005G014082P03AtanShifted.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e1c143c52f267cf
  have hBridge11 : q11EdgeS005G014082P03AtanPositive.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32f2be80854b1016
  have hBridge12 : q11EdgeS005G014082P03AtanPositive.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f6e407b17e598f6
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G014082P03AtanShifted.lo = q11EdgeS005G014082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G014082P03AtanShifted.hi = q11EdgeS005G014082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G014082P03AtanValue_exact : atanI q11EdgeS005G014082P03AtanArgument = q11EdgeS005G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G014082P03AtanArgument q11EdgeS005G014082P03AtanMagnitude q11EdgeS005G014082P03AtanPositive q11EdgeS005G014082P03AtanValue
    q11EdgeS005G014082P03AtanMagnitude_exact q11EdgeS005G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03AtanArgument = N3.frac (5812299312080639031) (61879646842187500000) := by simp only [q11EdgeS005G014082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (61879646842187500000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 61879646842187500000 ≤ (5812299312080639031 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G014082P03AtanPositive.lo = N3.frac (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32f2be80854b1016
  have hBridge10 : q11EdgeS005G014082P03AtanPositive.hi = N3.frac (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f6e407b17e598f6
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (102974007459 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9367565394115681972504888997244358658845880696374946710916660732700691695863048313155507540711412764185277155906175281766656538652974251769612813703250444288 rfl
  have hInt13 : (1767592625237280151704227281237270652193458662061538435734661470327101102087645365538142739956309235438686199174713204161498537953260727152984445517967651053 : Int) * 1099511627776 < ((102974007459 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9506019237267576975942359629136339429038745347018314529694521305813272702095168048408255826817592388949019251969145473255447950449029912081546677530470121471 rfl
  have hBridge14 : (rdn q11EdgeS005G014082P03AtanPositive.lo) = N3.frac (102974007459) 1099511627776 := root129_rdn_cert (102974007459 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((102974007461 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9508995784169183711728967485433603700683074696617306781353240462575505908816622513471089947033178360241537902404639306965608437740944761930825983816103886847 rfl
  have hInt17 : (1767592625254574207120356658543759954397749262636690256295916716203199228122775172135132060054345482378505638777502117663919906983805843908249975849577615123 : Int) * 1099511627776 ≤ (102974007461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9364588847214075236718281140947094387201551346775954459257941575938458489141593848092673420495826792892758505470681448056496051361059401920333507417616678912 rfl
  have hBridge18 : (rup q11EdgeS005G014082P03AtanPositive.hi) = N3.frac (102974007461) 1099511627776 := root129_rup_cert (102974007461 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G014082P03AtanValue.lo = N3.frac (102974007459) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G014082P03AtanValue.hi = N3.frac (102974007461) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (102974007459 : Int) * 1099511627776 = (102974007459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G014082P03AtanPositive.lo) = q11EdgeS005G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (102974007461 : Int) * 1099511627776 = (102974007461 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G014082P03AtanPositive.hi) = q11EdgeS005G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G014082P03 : EV := ⟨⟨((2388287531 : Rat) / 274877906944), ((9553150127 : Rat) / 1099511627776)⟩, ⟨((24191058609 : Rat) / 274877906944), ((96764234437 : Rat) / 1099511627776)⟩, ⟨((102974007459 : Rat) / 1099511627776), ((102974007461 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G014082P03AtU_exact : edge q11EdgeS005G014082P03U q11EdgeS005G014082Y = q11EdgeS005G014082P03 := by
  refine q11Edge082_exact q11EdgeS005G014082P03U q11EdgeS005G014082Y q11EdgeS005G014082P03LogArgument q11EdgeS005G014082P03AtanArgument q11EdgeS005G014082P03LogValue q11EdgeS005G014082P03AtanValue q11EdgeS005G014082P03
    q11EdgeS005G014082P03LogArgument_exact q11EdgeS005G014082P03AtanArgument_exact q11EdgeS005G014082P03LogValue_exact q11EdgeS005G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G014082P03U = N3.frac (5812299312080639031) (56916014496800001250) := by simp only [q11EdgeS005G014082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G014082Y = N3.frac (49503717473750000) (45532811597440001) := by simp only [q11EdgeS005G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (56916014496800001250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 56916014496800001250 ≤ (5812299312080639031 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (45532811597440001 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 45532811597440001 ≤ (49503717473750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G014082P03LogValue.lo = N3.frac (24191058609) (137438953472) := by simp only [q11EdgeS005G014082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G014082P03LogValue.hi = N3.frac (96764234437) (549755813888) := by simp only [q11EdgeS005G014082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (24191058609 : Int) * (274877906944 : Int) = (24191058609 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) = N3.frac (24191058609) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (96764234437 : Int) * (1099511627776 : Int) = (96764234437 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) = N3.frac (96764234437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G014082P03AtanValue.lo = N3.frac (102974007459) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G014082P03AtanValue.hi = N3.frac (102974007461) (1099511627776) := by simp only [q11EdgeS005G014082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((24191058609 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-250686848335 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-250686848335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3128990987294949145875316736000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5812299312080639031 : Int) * (-250686848335 : Int) * (3128990987294949145875316736000 : Int) = (-291413399225036798010835672677 : Int) * 56916014496800001250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-291413399225036798010835672677) (3128990987294949145875316736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (49503717473750000 : Int) * (102974007459 : Int) * (3128990987294949145875316736 : Int) = (318599760774385071043828125 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.lo) = N3.frac (318599760774385071043828125) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3128990987294949145875316736000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3128990987294949145875316736000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-291413399225036798010835672677 : Int) * 3128990987294949145875316736 + (318599760774385071043828125 : Int) * 3128990987294949145875316736000) * (3128990987294949145875316736000 : Int) = (27186361549348273032992452323 : Int) * 3128990987294949145875316736000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.lo)) = N3.frac (27186361549348273032992452323) (3128990987294949145875316736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((96764234437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1002747393339 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1002747393339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (56916014496800001250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (62579819745898982917506334720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5812299312080639031 : Int) * (-1002747393339 : Int) * (62579819745898982917506334720000 : Int) = (-5828267984494923660904632814509 : Int) * 56916014496800001250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-5828267984494923660904632814509) (62579819745898982917506334720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (45532811597440001 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (49503717473750000 : Int) * (102974007461 : Int) * (3128990987294949145875316736 : Int) = (318599760780573035728046875 : Int) * 45532811597440001 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.hi) = N3.frac (318599760780573035728046875) (3128990987294949145875316736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (62579819745898982917506334720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128990987294949145875316736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (62579819745898982917506334720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-5828267984494923660904632814509 : Int) * 3128990987294949145875316736 + (318599760780573035728046875 : Int) * 62579819745898982917506334720000) * (62579819745898982917506334720000 : Int) = (543727231116537053656304685491 : Int) * 62579819745898982917506334720000 * 3128990987294949145875316736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.hi)) = N3.frac (543727231116537053656304685491) (62579819745898982917506334720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3128990987294949145875316736000 : Nat) := by decide +kernel
  have hInt79 : (9553150124 : Int) * 3128990987294949145875316736000 ≤ (27186361549348273032992452323 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (27186361549348273032992452323 : Int) * 1099511627776 < ((9553150124 : Int)+1) * 3128990987294949145875316736000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.lo))) = N3.frac (9553150124) 1099511627776 := root129_rdn_cert (9553150124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (62579819745898982917506334720000 : Nat) := by decide +kernel
  have hInt83 : ((9553150127 : Int)-1) * 62579819745898982917506334720000 < (543727231116537053656304685491 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (543727231116537053656304685491 : Int) * 1099511627776 ≤ (9553150127 : Int) * 62579819745898982917506334720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.hi))) = N3.frac (9553150127) 1099511627776 := root129_rup_cert (9553150127 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G014082P03.g.lo = N3.frac (2388287531) (274877906944) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (9553150124 : Int) * 274877906944 = (2388287531 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.lo))) = q11EdgeS005G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G014082P03.g.hi = N3.frac (9553150127) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9553150127 : Int) * 1099511627776 = (9553150127 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G014082Y * q11EdgeS005G014082P03AtanValue.hi))) = q11EdgeS005G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G014082P03.l.lo = N3.frac (24191058609) (274877906944) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (24191058609 : Int) * 274877906944 = (24191058609 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.lo) = q11EdgeS005G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G014082P03.l.hi = N3.frac (96764234437) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (96764234437 : Int) * 1099511627776 = (96764234437 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G014082P03LogValue.hi) = q11EdgeS005G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G014082P03.a.lo = N3.frac (102974007459) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (102974007459 : Int) * 1099511627776 = (102974007459 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G014082P03AtanValue.lo = q11EdgeS005G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G014082P03.a.hi = N3.frac (102974007461) (1099511627776) := by simp only [q11EdgeS005G014082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (102974007461 : Int) * 1099511627776 = (102974007461 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G014082P03AtanValue.hi = q11EdgeS005G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G014082P03_exact : edge (q11EdgeS005G014082X - pinnedEdge 3) q11EdgeS005G014082Y = q11EdgeS005G014082P03 := by
  rw [q11EdgeS005G014082P03U_exact]
  exact q11EdgeS005G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
