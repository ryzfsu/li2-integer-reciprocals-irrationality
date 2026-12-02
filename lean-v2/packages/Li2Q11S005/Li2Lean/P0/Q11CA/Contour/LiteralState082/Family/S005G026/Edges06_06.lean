/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G026.Coordinates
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

def q11EdgeS005G026082P06U : Rat := ((-10390129833480052405911 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082P06LogArgument : Rat := ((177188417826760822239224688598146939507739921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082P06AtanArgument : Rat := ((-10390129833480052405911 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082P06U_exact : q11EdgeS005G026082X - pinnedEdge 6 = q11EdgeS005G026082P06U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (32 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-10390129833480052405911 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 6) = N3.frac (-10390129833480052405911) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P06U = N3.frac (-10390129833480052405911) (11811754332707400805000) := by simp only [q11EdgeS005G026082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10390129833480052405911 : Int) * 11811754332707400805000 = (-10390129833480052405911 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 6) = q11EdgeS005G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P06LogArgument_exact : q11EdgeS005G026082P06U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P06LogArgument := by
  have hBridge1 : q11EdgeS005G026082P06U = N3.frac (-10390129833480052405911) (11811754332707400805000) := by simp only [q11EdgeS005G026082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10390129833480052405911 : Int) * (-10390129833480052405911 : Int) * (139517540416232055270338490418914648025000000 : Int) = (107954797956572221537349063598146939507739921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06U * q11EdgeS005G026082P06U) = N3.frac (107954797956572221537349063598146939507739921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06U ^ 2) = (q11EdgeS005G026082P06U * q11EdgeS005G026082P06U) := pow_two q11EdgeS005G026082P06U
  have hBridge8 : (q11EdgeS005G026082P06U ^ 2) = N3.frac (107954797956572221537349063598146939507739921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((107954797956572221537349063598146939507739921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P06U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P06LogArgument = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 = (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P06U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P06AtanArgument_exact : q11EdgeS005G026082P06U / q11EdgeS005G026082Y = q11EdgeS005G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P06U = N3.frac (-10390129833480052405911) (11811754332707400805000) := by simp only [q11EdgeS005G026082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10390129833480052405911 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-10390129833480052405911 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06U / q11EdgeS005G026082Y) = N3.frac (-10390129833480052405911) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P06AtanArgument = N3.frac (-10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10390129833480052405911 : Int) * 8320674243725000000000 = (-10390129833480052405911 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P06U / q11EdgeS005G026082Y) = q11EdgeS005G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P06LogK : Int := 0
def q11EdgeS005G026082P06LogDown : Rat := ((174548595401 : Rat) / 137438953472)
def q11EdgeS005G026082P06LogUp : Rat := ((1396388763209 : Rat) / 1099511627776)
def q11EdgeS005G026082P06LogY : Rat := ((37109641929 : Rat) / 311987548873)
theorem q11EdgeS005G026082P06LogK_exact : logRed q11EdgeS005G026082P06LogArgument = q11EdgeS005G026082P06LogK := by
  have hBridge1 : q11EdgeS005G026082P06LogArgument = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (38995929271252828296640840265883957008138481 : Int) * 177188417826760822239224688598146939507739921 + (-49525149229577902173022862563133379751751348 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P06LogArgument.num = (177188417826760822239224688598146939507739921 : Int) ∧ q11EdgeS005G026082P06LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (38995929271252828296640840265883957008138481) (-49525149229577902173022862563133379751751348) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 177188417826760822239224688598146939507739921 := by decide +kernel
  have hInt6 : (177188417826760822239224688598146939507739921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 177188417826760822239224688598146939507739921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (177188417826760822239224688598146939507739921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P06LogArgument / pow2z (0 : Int)) = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (177188417826760822239224688598146939507739921 : Int) * 3 ≤ (4 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 139517540416232055270338490418914648025000000 ≤ (177188417826760822239224688598146939507739921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 177188417826760822239224688598146939507739921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G026082P06LogDown_exact : rdn (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK) = q11EdgeS005G026082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogArgument = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177188417826760822239224688598146939507739921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK) = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : (1396388763208 : Int) * 139517540416232055270338490418914648025000000 ≤ (177188417826760822239224688598146939507739921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (177188417826760822239224688598146939507739921 : Int) * 1099511627776 < ((1396388763208 : Int)+1) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK)) = N3.frac (1396388763208) 1099511627776 := root129_rdn_cert (1396388763208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P06LogDown = N3.frac (174548595401) (137438953472) := by simp only [q11EdgeS005G026082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1396388763208 : Int) * 137438953472 = (174548595401 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK)) = q11EdgeS005G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P06LogUp_exact : rup (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK) = q11EdgeS005G026082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogArgument = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (177188417826760822239224688598146939507739921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (177188417826760822239224688598146939507739921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK) = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : ((1396388763209 : Int)-1) * 139517540416232055270338490418914648025000000 < (177188417826760822239224688598146939507739921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (177188417826760822239224688598146939507739921 : Int) * 1099511627776 ≤ (1396388763209 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK)) = N3.frac (1396388763209) 1099511627776 := root129_rup_cert (1396388763209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P06LogUp = N3.frac (1396388763209) (1099511627776) := by simp only [q11EdgeS005G026082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1396388763209 : Int) * 1099511627776 = (1396388763209 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P06LogArgument / pow2z q11EdgeS005G026082P06LogK)) = q11EdgeS005G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P06LogY_exact : logCoordinate q11EdgeS005G026082P06LogDown = q11EdgeS005G026082P06LogY := by
  have hBridge1 : q11EdgeS005G026082P06LogDown = N3.frac (174548595401) (137438953472) := by simp only [q11EdgeS005G026082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174548595401 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (37109641929 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P06LogDown - (1 : Rat)) = N3.frac (37109641929) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((174548595401 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (311987548873 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P06LogDown + (1 : Rat)) = N3.frac (311987548873) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37109641929 : Int) * 137438953472 * (311987548873 : Int) = (37109641929 : Int) * 137438953472 * (311987548873 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P06LogDown - (1 : Rat)) / (q11EdgeS005G026082P06LogDown + (1 : Rat))) = N3.frac (37109641929) (311987548873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P06LogDown = ((q11EdgeS005G026082P06LogDown - (1 : Rat)) / (q11EdgeS005G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P06LogDown = N3.frac (37109641929) (311987548873) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37109641929 : Int) * 311987548873 = (37109641929 : Int) * 311987548873 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P06LogDown = q11EdgeS005G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P06LogH0 : Rat := ((482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404 : Rat) / 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695)
def q11EdgeS005G026082P06LogH1 : Rat := ((4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247 : Rat) / 14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365)
def q11EdgeS005G026082P06LogH2 : Rat := ((10247820001508746384692518473071285317782965590754347145197930473875104 : Rat) / 50720819516124653832882274642999464032286797365539572837884857399117895)
def q11EdgeS005G026082P06LogH3 : Rat := ((15053979680126006356422917676396817046757061105 : Rat) / 104217759772467170061362956335281761509311843051)
def q11EdgeS005G026082P06LogH4 : Rat := ((1083092666886495552840788 : Rat) / 9636286834526473793442771)
def q11EdgeS005G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P06LogP1 : Rat := ((1377125524098594841041 : Rat) / 97336230651782563570129)
def q11EdgeS005G026082P06LogP2 : Rat := ((1896474709123829520274288603647900057963681 : Rat) / 9474341797497015460123905121389251046301076641)
def q11EdgeS005G026082P06LogP3 : Rat := ((2611683727741883931478739000962469450418887129042227814346231921 : Rat) / 922196718474993706052404993509081164223396315737083142506997407256689)
def q11EdgeS005G026082P06LogP4 : Rat := ((3596616322346313787870915909661695654113123778550002404310968657564627199588315069761 : Rat) / 89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881)
def q11EdgeS005G026082P06LogP5 : Rat := ((4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201 : Rat) / 8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649)
def q11EdgeS005G026082P06LogP6 : Rat := ((6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241 : Rat) / 850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721)
theorem q11EdgeS005G026082P06LogH6_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 6 0 = q11EdgeS005G026082P06LogH6 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P06LogH5_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 5 1 = q11EdgeS005G026082P06LogH5 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 97336230651782563570129 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH6)) = q11EdgeS005G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 5 0 q11EdgeS005G026082P06LogH6 q11EdgeS005G026082P06LogH5 q11EdgeS005G026082P06LogH6_exact hBridge32
theorem q11EdgeS005G026082P06LogH4_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 4 2 = q11EdgeS005G026082P06LogH4 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH4 = N3.frac (1083092666886495552840788) (9636286834526473793442771) := by simp only [q11EdgeS005G026082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1070698537169608199271419 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (1 : Int) * (1070698537169608199271419 : Int) = (1377125524098594841041 : Int) * 97336230651782563570129 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH5) = N3.frac (1377125524098594841041) (1070698537169608199271419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1070698537169608199271419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9636286834526473793442771 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1070698537169608199271419 + (1377125524098594841041 : Int) * 9) * (9636286834526473793442771 : Int) = (1083092666886495552840788 : Int) * 9 * 1070698537169608199271419 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH5)) = N3.frac (1083092666886495552840788) (9636286834526473793442771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9636286834526473793442771 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9636286834526473793442771 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1083092666886495552840788 : Int) * 9636286834526473793442771 = (1083092666886495552840788 : Int) * 9636286834526473793442771 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH5)) = q11EdgeS005G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 4 1 q11EdgeS005G026082P06LogH5 q11EdgeS005G026082P06LogH4 q11EdgeS005G026082P06LogH5_exact hBridge32
theorem q11EdgeS005G026082P06LogH3_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 3 3 = q11EdgeS005G026082P06LogH3 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH3 = N3.frac (15053979680126006356422917676396817046757061105) (104217759772467170061362956335281761509311843051) := by simp only [q11EdgeS005G026082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH4 = N3.frac (1083092666886495552840788) (9636286834526473793442771) := by simp only [q11EdgeS005G026082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9636286834526473793442771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (1083092666886495552840788 : Int) * (104217759772467170061362956335281761509311843051 : Int) = (165728284059267776228209628499422545426797812 : Int) * 97336230651782563570129 * 9636286834526473793442771 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH4) = N3.frac (165728284059267776228209628499422545426797812) (104217759772467170061362956335281761509311843051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 104217759772467170061362956335281761509311843051 + (165728284059267776228209628499422545426797812 : Int) * 7) * (104217759772467170061362956335281761509311843051 : Int) = (15053979680126006356422917676396817046757061105 : Int) * 7 * 104217759772467170061362956335281761509311843051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH4)) = N3.frac (15053979680126006356422917676396817046757061105) (104217759772467170061362956335281761509311843051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15053979680126006356422917676396817046757061105 : Int) * 104217759772467170061362956335281761509311843051 = (15053979680126006356422917676396817046757061105 : Int) * 104217759772467170061362956335281761509311843051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH4)) = q11EdgeS005G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 3 2 q11EdgeS005G026082P06LogH4 q11EdgeS005G026082P06LogH3 q11EdgeS005G026082P06LogH4_exact hBridge32
theorem q11EdgeS005G026082P06LogH2_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 2 4 = q11EdgeS005G026082P06LogH2 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH2 = N3.frac (10247820001508746384692518473071285317782965590754347145197930473875104) (50720819516124653832882274642999464032286797365539572837884857399117895) := by simp only [q11EdgeS005G026082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH3 = N3.frac (15053979680126006356422917676396817046757061105) (104217759772467170061362956335281761509311843051) := by simp only [q11EdgeS005G026082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104217759772467170061362956335281761509311843051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10144163903224930766576454928599892806457359473107914567576971479823579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (15053979680126006356422917676396817046757061105 : Int) * (10144163903224930766576454928599892806457359473107914567576971479823579 : Int) = (20731219656763123623212708894278502265121223529286515524191798810305 : Int) * 97336230651782563570129 * 104217759772467170061362956335281761509311843051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH3) = N3.frac (20731219656763123623212708894278502265121223529286515524191798810305) (10144163903224930766576454928599892806457359473107914567576971479823579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10144163903224930766576454928599892806457359473107914567576971479823579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50720819516124653832882274642999464032286797365539572837884857399117895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10144163903224930766576454928599892806457359473107914567576971479823579 + (20731219656763123623212708894278502265121223529286515524191798810305 : Int) * 5) * (50720819516124653832882274642999464032286797365539572837884857399117895 : Int) = (10247820001508746384692518473071285317782965590754347145197930473875104 : Int) * 5 * 10144163903224930766576454928599892806457359473107914567576971479823579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH3)) = N3.frac (10247820001508746384692518473071285317782965590754347145197930473875104) (50720819516124653832882274642999464032286797365539572837884857399117895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50720819516124653832882274642999464032286797365539572837884857399117895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50720819516124653832882274642999464032286797365539572837884857399117895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10247820001508746384692518473071285317782965590754347145197930473875104 : Int) * 50720819516124653832882274642999464032286797365539572837884857399117895 = (10247820001508746384692518473071285317782965590754347145197930473875104 : Int) * 50720819516124653832882274642999464032286797365539572837884857399117895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH3)) = q11EdgeS005G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 2 3 q11EdgeS005G026082P06LogH3 q11EdgeS005G026082P06LogH2 q11EdgeS005G026082P06LogH3_exact hBridge32
theorem q11EdgeS005G026082P06LogH1_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 1 5 = q11EdgeS005G026082P06LogH1 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH1 = N3.frac (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247) (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365) := by simp only [q11EdgeS005G026082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH2 = N3.frac (10247820001508746384692518473071285317782965590754347145197930473875104) (50720819516124653832882274642999464032286797365539572837884857399117895) := by simp only [q11EdgeS005G026082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50720819516124653832882274642999464032286797365539572837884857399117895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (10247820001508746384692518473071285317782965590754347145197930473875104 : Int) * (4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455 : Int) = (14112534490445795339668325311077915977119792422409918530566601603611343008108381682167343264 : Int) * 97336230651782563570129 * 50720819516124653832882274642999464032286797365539572837884857399117895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH2) = N3.frac (14112534490445795339668325311077915977119792422409918530566601603611343008108381682167343264) (4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455 + (14112534490445795339668325311077915977119792422409918530566601603611343008108381682167343264 : Int) * 3) * (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 : Int) = (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247 : Int) * 3 * 4936973387268943784745367460166579130094834168864398903086783350737228201812881406366571358455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH2)) = N3.frac (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247) (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247 : Int) * 14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 = (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247 : Int) * 14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH2)) = q11EdgeS005G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 1 4 q11EdgeS005G026082P06LogH2 q11EdgeS005G026082P06LogH1 q11EdgeS005G026082P06LogH2_exact hBridge32
theorem q11EdgeS005G026082P06LogH0_exact : hsum (q11EdgeS005G026082P06LogY ^ 2) 0 6 = q11EdgeS005G026082P06LogH0 := by
  have hBridge1 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge8 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P06LogH0 = N3.frac (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404) (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695) := by simp only [q11EdgeS005G026082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P06LogH1 = N3.frac (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247) (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365) := by simp only [q11EdgeS005G026082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1377125524098594841041 : Int) * (4979310990740281170764372436099812878026193546131628658678483155548062230837206551413073388247 : Int) * (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) = (2285712085924367743607320705514090000919050951220258188023723763724714599558184767898643952841720360357160080881709 : Int) * 97336230651782563570129 * 14810920161806831354236102380499737390284502506593196709260350052211684605438644219099714075365 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH1) = N3.frac (2285712085924367743607320705514090000919050951220258188023723763724714599558184767898643952841720360357160080881709) (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 + (2285712085924367743607320705514090000919050951220258188023723763724714599558184767898643952841720360357160080881709 : Int) * 1) * (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) = (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404 : Int) * 1 * 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH1)) = N3.frac (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404) (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404 : Int) * 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 = (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404 : Int) * 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P06LogY ^ 2) * q11EdgeS005G026082P06LogH1)) = q11EdgeS005G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 0 5 q11EdgeS005G026082P06LogH1 q11EdgeS005G026082P06LogH0 q11EdgeS005G026082P06LogH1_exact hBridge32
theorem q11EdgeS005G026082P06LogP0_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P06LogP0 := by
  have hBridge1 : q11EdgeS005G026082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P06LogP1_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P06LogP1 := by
  have hBridge1 : q11EdgeS005G026082P06LogP1 = N3.frac (1377125524098594841041) (97336230651782563570129) := by simp only [q11EdgeS005G026082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1377125524098594841041 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 1 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP0 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1377125524098594841041 : Int) * 97336230651782563570129 = (1377125524098594841041 : Int) * 97336230651782563570129 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP0 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 0 q11EdgeS005G026082P06LogP0 q11EdgeS005G026082P06LogP1 q11EdgeS005G026082P06LogP0_exact hBridge19
theorem q11EdgeS005G026082P06LogP2_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P06LogP2 := by
  have hBridge1 : q11EdgeS005G026082P06LogP2 = N3.frac (1896474709123829520274288603647900057963681) (9474341797497015460123905121389251046301076641) := by simp only [q11EdgeS005G026082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP1 = N3.frac (1377125524098594841041) (97336230651782563570129) := by simp only [q11EdgeS005G026082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9474341797497015460123905121389251046301076641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1377125524098594841041 : Int) * (1377125524098594841041 : Int) * (9474341797497015460123905121389251046301076641 : Int) = (1896474709123829520274288603647900057963681 : Int) * 97336230651782563570129 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP1 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (1896474709123829520274288603647900057963681) (9474341797497015460123905121389251046301076641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9474341797497015460123905121389251046301076641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9474341797497015460123905121389251046301076641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1896474709123829520274288603647900057963681 : Int) * 9474341797497015460123905121389251046301076641 = (1896474709123829520274288603647900057963681 : Int) * 9474341797497015460123905121389251046301076641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP1 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 1 q11EdgeS005G026082P06LogP1 q11EdgeS005G026082P06LogP2 q11EdgeS005G026082P06LogP1_exact hBridge19
theorem q11EdgeS005G026082P06LogP3_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P06LogP3 := by
  have hBridge1 : q11EdgeS005G026082P06LogP3 = N3.frac (2611683727741883931478739000962469450418887129042227814346231921) (922196718474993706052404993509081164223396315737083142506997407256689) := by simp only [q11EdgeS005G026082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP2 = N3.frac (1896474709123829520274288603647900057963681) (9474341797497015460123905121389251046301076641) := by simp only [q11EdgeS005G026082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (9474341797497015460123905121389251046301076641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (922196718474993706052404993509081164223396315737083142506997407256689 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1896474709123829520274288603647900057963681 : Int) * (1377125524098594841041 : Int) * (922196718474993706052404993509081164223396315737083142506997407256689 : Int) = (2611683727741883931478739000962469450418887129042227814346231921 : Int) * 9474341797497015460123905121389251046301076641 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP2 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (2611683727741883931478739000962469450418887129042227814346231921) (922196718474993706052404993509081164223396315737083142506997407256689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (922196718474993706052404993509081164223396315737083142506997407256689 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (922196718474993706052404993509081164223396315737083142506997407256689 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2611683727741883931478739000962469450418887129042227814346231921 : Int) * 922196718474993706052404993509081164223396315737083142506997407256689 = (2611683727741883931478739000962469450418887129042227814346231921 : Int) * 922196718474993706052404993509081164223396315737083142506997407256689 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP2 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 2 q11EdgeS005G026082P06LogP2 q11EdgeS005G026082P06LogP3 q11EdgeS005G026082P06LogP2_exact hBridge19
theorem q11EdgeS005G026082P06LogP4_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P06LogP4 := by
  have hBridge1 : q11EdgeS005G026082P06LogP4 = N3.frac (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761) (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881) := by simp only [q11EdgeS005G026082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP3 = N3.frac (2611683727741883931478739000962469450418887129042227814346231921) (922196718474993706052404993509081164223396315737083142506997407256689) := by simp only [q11EdgeS005G026082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (922196718474993706052404993509081164223396315737083142506997407256689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2611683727741883931478739000962469450418887129042227814346231921 : Int) * (1377125524098594841041 : Int) * (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 : Int) = (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761 : Int) * 922196718474993706052404993509081164223396315737083142506997407256689 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP3 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761) (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761 : Int) * 89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 = (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761 : Int) * 89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP3 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 3 q11EdgeS005G026082P06LogP3 q11EdgeS005G026082P06LogP4 q11EdgeS005G026082P06LogP3_exact hBridge19
theorem q11EdgeS005G026082P06LogP5_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P06LogP5 := by
  have hBridge1 : q11EdgeS005G026082P06LogP5 = N3.frac (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201) (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649) := by simp only [q11EdgeS005G026082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP4 = N3.frac (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761) (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881) := by simp only [q11EdgeS005G026082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3596616322346313787870915909661695654113123778550002404310968657564627199588315069761 : Int) * (1377125524098594841041 : Int) * (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 : Int) = (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201 : Int) * 89763152495798977904461226548483256910815166706625434601577879104313240032961480115755842881 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP4 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201) (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201 : Int) * 8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 = (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201 : Int) * 8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP4 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 4 q11EdgeS005G026082P06LogP4 q11EdgeS005G026082P06LogP5 q11EdgeS005G026082P06LogP4_exact hBridge19
theorem q11EdgeS005G026082P06LogP6_exact : (q11EdgeS005G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P06LogP6 := by
  have hBridge1 : q11EdgeS005G026082P06LogP6 = N3.frac (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241) (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721) := by simp only [q11EdgeS005G026082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P06LogP5 = N3.frac (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201) (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649) := by simp only [q11EdgeS005G026082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge10 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge9.trans hBridge8
  have hInt11 : (8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4952992137892728099177360740520238838339231137916335978016097344019471564023028555649548584708110620861201 : Int) * (1377125524098594841041 : Int) * (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 : Int) = (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241 : Int) * 8737206915362220994921836894032755293406830136823218380851877828296593814569968789068478563382054282119246948901649 * 97336230651782563570129 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P06LogP5 * (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241) (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241 : Int) * 850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 = (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241 : Int) * 850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P06LogP5 * (q11EdgeS005G026082P06LogY ^ 2)) = q11EdgeS005G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06LogY ^ 2) 5 q11EdgeS005G026082P06LogP5 q11EdgeS005G026082P06LogP6 q11EdgeS005G026082P06LogP5_exact hBridge19
def q11EdgeS005G026082P06LogPositive : QI := ⟨((16425559043 : Rat) / 68719476736), ((131404472347 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P06LogPositive_exact : logPos q11EdgeS005G026082P06LogArgument q11EdgeS005G026082P06LogK = q11EdgeS005G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P06LogArgument q11EdgeS005G026082P06LogK q11EdgeS005G026082P06LogDown q11EdgeS005G026082P06LogUp q11EdgeS005G026082P06LogY q11EdgeS005G026082P06LogH0 q11EdgeS005G026082P06LogP6 q11EdgeS005G026082P06LogPositive
    q11EdgeS005G026082P06LogDown_exact q11EdgeS005G026082P06LogUp_exact q11EdgeS005G026082P06LogY_exact q11EdgeS005G026082P06LogH0_exact q11EdgeS005G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06LogDown = N3.frac (174548595401) (137438953472) := by simp only [q11EdgeS005G026082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P06LogUp = N3.frac (1396388763209) (1099511627776) := by simp only [q11EdgeS005G026082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P06LogY = N3.frac (37109641929) (311987548873) := by simp only [q11EdgeS005G026082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P06LogH0 = N3.frac (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404) (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695) := by simp only [q11EdgeS005G026082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P06LogP6 = N3.frac (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241) (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721) := by simp only [q11EdgeS005G026082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (174548595401 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (311987548873 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 311987548873 ≤ (37109641929 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37109641929 : Int) * (482832092430846522464308349877315631138294708476497269134877004320037374400906468166664964938854705876915742270472404 : Int) * (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) = (17917726061938545643005337546592034151256759311238254769741629235772773083914949926684973942990237514448955142560480382115827316 : Int) * 311987548873 * 480546380344922154720701029171801541137375657525277010946853280556312659801348283398766320986012985516558582189590695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0) = N3.frac (17917726061938545643005337546592034151256759311238254769741629235772773083914949926684973942990237514448955142560480382115827316) (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (17917726061938545643005337546592034151256759311238254769741629235772773083914949926684973942990237514448955142560480382115827316 : Int) * (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) = (35835452123877091286010675093184068302513518622476509539483258471545546167829899853369947885980475028897910285120960764231654632 : Int) * 1 * 149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) = N3.frac (35835452123877091286010675093184068302513518622476509539483258471545546167829899853369947885980475028897910285120960764231654632) (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (265328808699647874047148862517596152581790946030811103671829625544721176216207524330320624350337410046442878940853022950414943926547684086099505003433 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37109641929 : Int) * (6820891893751742911882003158374187907930571966469561442362489229027469431981094838629517909987286291016149448441577931119350241 : Int) * (265328808699647874047148862517596152581790946030811103671829625544721176216207524330320624350337410046442878940853022950414943926547684086099505003433 : Int) = (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 311987548873 * 850446787566046797809988262831170425847185299415277744617846589484209490298287928144860650271446289771379811512344228238680963876735242721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) = N3.frac (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889) (265328808699647874047148862517596152581790946030811103671829625544721176216207524330320624350337410046442878940853022950414943926547684086099505003433) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (311987548873 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (37109641929 : Int) * (37109641929 : Int) * (97336230651782563570129 : Int) = (1377125524098594841041 : Int) * 311987548873 * 311987548873 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) = N3.frac (1377125524098594841041) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082P06LogY ^ 2) = (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogY) := pow_two q11EdgeS005G026082P06LogY
  have hBridge38 : (q11EdgeS005G026082P06LogY ^ 2) = N3.frac (1377125524098594841041) (97336230651782563570129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 97336230651782563570129 - (1377125524098594841041 : Int) * 1) * (97336230651782563570129 : Int) = (95959105127683968729088 : Int) * 1 * 97336230651782563570129 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2)) = N3.frac (95959105127683968729088) (97336230651782563570129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (265328808699647874047148862517596152581790946030811103671829625544721176216207524330320624350337410046442878940853022950414943926547684086099505003433 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (97336230651782563570129 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (261574902550907288801015979360573292298139285200710138022593623177121920636556723090042536655314506689675314059978185748498371399855455812360681291776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (95959105127683968729088 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 97336230651782563570129 * (261574902550907288801015979360573292298139285200710138022593623177121920636556723090042536655314506689675314059978185748498371399855455812360681291776 : Int) = (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 265328808699647874047148862517596152581790946030811103671829625544721176216207524330320624350337410046442878940853022950414943926547684086099505003433 * (95959105127683968729088 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))) = N3.frac (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889) (261574902550907288801015979360573292298139285200710138022593623177121920636556723090042536655314506689675314059978185748498371399855455812360681291776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (261574902550907288801015979360573292298139285200710138022593623177121920636556723090042536655314506689675314059978185748498371399855455812360681291776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * (130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 : Int) = (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 1 * 261574902550907288801015979360573292298139285200710138022593623177121920636556723090042536655314506689675314059978185748498371399855455812360681291776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2)))) = N3.frac (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889) (130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G026082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G026082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G026082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1396388763209 : Int) * 137438953472 - (174548595401 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1396388763208 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (174548595401 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1396388763208 : Int) = (1 : Int) * 1099511627776 * (174548595401 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) / q11EdgeS005G026082P06LogDown) = N3.frac (1) (1396388763208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((35835452123877091286010675093184068302513518622476509539483258471545546167829899853369947885980475028897910285120960764231654632 : Int) * 130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 - (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735) * (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) = (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913 : Int) * 149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 * 130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) = N3.frac (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913) (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913 : Int) * 1 + (0 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) * (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) = (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogK : Rat) * L2.lo)) = N3.frac (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913) (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((35835452123877091286010675093184068302513518622476509539483258471545546167829899853369947885980475028897910285120960764231654632 : Int) * 130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 + (253120855813545891879604936706513191059465145067850819403736747110328663525811450558931446729520647202019795588017804099587713606649854889 : Int) * 149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735) * (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) = (1719368958840525426163113064141928977698622813008778163396455112881409058761296757547382709664235016358563532515528409585921396957230092394099936186703 : Int) * 149924487323604647343305180003558832029053707959127871685644743873122976578441770038167262116530131868259961811642514308178536735 * 130787451275453644400507989680286646149069642600355069011296811588560960318278361545021268327657253344837657029989092874249185699927727906180340645888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) = N3.frac (1719368958840525426163113064141928977698622813008778163396455112881409058761296757547382709664235016358563532515528409585921396957230092394099936186703) (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1396388763208 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1719368958840525426163113064141928977698622813008778163396455112881409058761296757547382709664235016358563532515528409585921396957230092394099936186703 : Int) * 1396388763208 + (1 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) * (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) = (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 * 1396388763208 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) / q11EdgeS005G026082P06LogDown)) = N3.frac (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183) (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183 : Int) * 1 + (0 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) * (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Int) = (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) / q11EdgeS005G026082P06LogDown)) + ((q11EdgeS005G026082P06LogK : Rat) * L2.hi)) = N3.frac (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183) (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Nat) := by decide +kernel
  have hInt113 : (262808944688 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 ≤ (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1719368958812682132023623016035172434660906361992236997438991522746998016579160604559543450102752557218316261323306232071239438506275443897368452148913 : Int) * 1099511627776 < ((262808944688 : Int)+1) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogK : Rat) * L2.lo))) = N3.frac (262808944688) 1099511627776 := root129_rdn_cert (262808944688 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 : Nat) := by decide +kernel
  have hInt117 : ((262808944694 : Int)-1) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 < (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1719368958845676792322508652375313849959924239786192107376551025789984487302171634009707360711869264859110385774510360917179105045204803438947613135183 : Int) * 1099511627776 ≤ (262808944694 : Int) * 7193309820149950442027939432415765538198830343019528795621324637370852817505309884976169758021148933966071136649400108083705213496025034839918735523840 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) / q11EdgeS005G026082P06LogDown)) + ((q11EdgeS005G026082P06LogK : Rat) * L2.hi))) = N3.frac (262808944694) 1099511627776 := root129_rup_cert (262808944694 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082P06LogPositive.lo = N3.frac (16425559043) (68719476736) := by simp only [q11EdgeS005G026082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082P06LogPositive.hi = N3.frac (131404472347) (549755813888) := by simp only [q11EdgeS005G026082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (262808944688 : Int) * 68719476736 = (16425559043 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogK : Rat) * L2.lo))) = q11EdgeS005G026082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (262808944694 : Int) * 549755813888 = (131404472347 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P06LogY * q11EdgeS005G026082P06LogP6) / ((1 : Rat) - (q11EdgeS005G026082P06LogY ^ 2))))) + ((q11EdgeS005G026082P06LogUp - q11EdgeS005G026082P06LogDown) / q11EdgeS005G026082P06LogDown)) + ((q11EdgeS005G026082P06LogK : Rat) * L2.hi))) = q11EdgeS005G026082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082P06LogValue : QI := ⟨((16425559043 : Rat) / 68719476736), ((131404472347 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P06LogValue_exact : logI q11EdgeS005G026082P06LogArgument = q11EdgeS005G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P06LogArgument q11EdgeS005G026082P06LogK q11EdgeS005G026082P06LogPositive q11EdgeS005G026082P06LogValue q11EdgeS005G026082P06LogK_exact q11EdgeS005G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06LogArgument = N3.frac (177188417826760822239224688598146939507739921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (177188417826760822239224688598146939507739921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P06LogPositive.lo = N3.frac (16425559043) (68719476736) := by simp only [q11EdgeS005G026082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P06LogPositive.hi = N3.frac (131404472347) (549755813888) := by simp only [q11EdgeS005G026082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P06LogValue.lo = N3.frac (16425559043) (68719476736) := by simp only [q11EdgeS005G026082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P06LogValue.hi = N3.frac (131404472347) (549755813888) := by simp only [q11EdgeS005G026082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (16425559043 : Int) * 68719476736 = (16425559043 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P06LogPositive.lo = q11EdgeS005G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (131404472347 : Int) * 549755813888 = (131404472347 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P06LogPositive.hi = q11EdgeS005G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P06AtanMagnitude : Rat := ((10390129833480052405911 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P06AtanReduced : Rat := ((8320674243725000000000 : Rat) / 10390129833480052405911)
def q11EdgeS005G026082P06AtanRatio : Rat := ((2112307474459842782267 : Rat) / 66522542065095209623644)
def q11EdgeS005G026082P06AtanDown : Rat := ((34913076943 : Rat) / 1099511627776)
def q11EdgeS005G026082P06AtanUp : Rat := ((2182067309 : Rat) / 68719476736)
def q11EdgeS005G026082P06AtanIndex : Nat := 3
theorem q11EdgeS005G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P06AtanArgument = q11EdgeS005G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P06AtanArgument = N3.frac (-10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10390129833480052405911 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P06AtanArgument) = N3.frac (10390129833480052405911) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10390129833480052405911) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082P06AtanMagnitude = N3.frac (10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10390129833480052405911 : Int) * 8320674243725000000000 = (10390129833480052405911 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P06AtanArgument) = q11EdgeS005G026082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P06AtanMagnitude = q11EdgeS005G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P06AtanMagnitude = N3.frac (10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (10390129833480052405911 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (10390129833480052405911 : Int) = (8320674243725000000000 : Int) * 1 * (10390129833480052405911 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082P06AtanMagnitude) = N3.frac (8320674243725000000000) (10390129833480052405911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082P06AtanReduced = N3.frac (8320674243725000000000) (10390129833480052405911) := by simp only [q11EdgeS005G026082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 10390129833480052405911 = (8320674243725000000000 : Int) * 10390129833480052405911 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082P06AtanMagnitude) = q11EdgeS005G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082P06AtanIndex_exact : atIdx q11EdgeS005G026082P06AtanReduced = q11EdgeS005G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P06AtanReduced = N3.frac (8320674243725000000000) (10390129833480052405911) := by simp only [q11EdgeS005G026082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10390129833480052405911 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10390129833480052405911 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (10390129833480052405911 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 10390129833480052405911 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (10390129833480052405911 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 10390129833480052405911 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082P06AtanIndex]
theorem q11EdgeS005G026082P06AtanRatio_exact : (q11EdgeS005G026082P06AtanReduced - (q11EdgeS005G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P06AtanReduced * ((q11EdgeS005G026082P06AtanIndex : Rat) / 4)) = q11EdgeS005G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P06AtanReduced = N3.frac (8320674243725000000000) (10390129833480052405911) := by simp only [q11EdgeS005G026082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41560519333920209623644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 4 - (3 : Int) * 10390129833480052405911) * (41560519333920209623644 : Int) = (2112307474459842782267 : Int) * 10390129833480052405911 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P06AtanReduced - ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2112307474459842782267) (41560519333920209623644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10390129833480052405911 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3463376611160017468637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (3 : Int) * (3463376611160017468637 : Int) = (2080168560931250000000 : Int) * 10390129833480052405911 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P06AtanReduced * ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2080168560931250000000) (3463376611160017468637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3463376611160017468637 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3463376611160017468637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3463376611160017468637 + (2080168560931250000000 : Int) * 1) * (3463376611160017468637 : Int) = (5543545172091267468637 : Int) * 1 * 3463376611160017468637 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P06AtanReduced * ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5543545172091267468637) (3463376611160017468637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (41560519333920209623644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3463376611160017468637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66522542065095209623644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5543545172091267468637 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2112307474459842782267 : Int) * 3463376611160017468637 * (66522542065095209623644 : Int) = (2112307474459842782267 : Int) * 41560519333920209623644 * (5543545172091267468637 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P06AtanReduced - ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P06AtanReduced * ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2112307474459842782267) (66522542065095209623644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P06AtanRatio = N3.frac (2112307474459842782267) (66522542065095209623644) := by simp only [q11EdgeS005G026082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (66522542065095209623644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (66522542065095209623644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2112307474459842782267 : Int) * 66522542065095209623644 = (2112307474459842782267 : Int) * 66522542065095209623644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P06AtanReduced - ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P06AtanReduced * ((q11EdgeS005G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P06AtanDown_exact : rdn q11EdgeS005G026082P06AtanRatio = q11EdgeS005G026082P06AtanDown := by
  have hBridge1 : q11EdgeS005G026082P06AtanRatio = N3.frac (2112307474459842782267) (66522542065095209623644) := by simp only [q11EdgeS005G026082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (66522542065095209623644 : Nat) := by decide +kernel
  have hInt3 : (34913076943 : Int) * 66522542065095209623644 ≤ (2112307474459842782267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2112307474459842782267 : Int) * 1099511627776 < ((34913076943 : Int)+1) * 66522542065095209623644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P06AtanRatio) = N3.frac (34913076943) 1099511627776 := root129_rdn_cert (34913076943 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34913076943 : Int) * 1099511627776 = (34913076943 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P06AtanRatio) = q11EdgeS005G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P06AtanUp_exact : rup q11EdgeS005G026082P06AtanRatio = q11EdgeS005G026082P06AtanUp := by
  have hBridge1 : q11EdgeS005G026082P06AtanRatio = N3.frac (2112307474459842782267) (66522542065095209623644) := by simp only [q11EdgeS005G026082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (66522542065095209623644 : Nat) := by decide +kernel
  have hInt3 : ((34913076944 : Int)-1) * 66522542065095209623644 < (2112307474459842782267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2112307474459842782267 : Int) * 1099511627776 ≤ (34913076944 : Int) * 66522542065095209623644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P06AtanRatio) = N3.frac (34913076944) 1099511627776 := root129_rup_cert (34913076944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P06AtanUp = N3.frac (2182067309) (68719476736) := by simp only [q11EdgeS005G026082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34913076944 : Int) * 68719476736 = (2182067309 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P06AtanRatio) = q11EdgeS005G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P06AtanH0 : Rat := ((8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G026082P06AtanH1 : Rat := ((2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G026082P06AtanH2 : Rat := ((1223543885205792654426602757365590131865593817674956984421401702582259322213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G026082P06AtanH3 : Rat := ((144575289468415462179550303037147429429455455098239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G026082P06AtanH4 : Rat := ((13287213709286270377740695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P06AtanP1 : Rat := ((1218922941627838225249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082P06AtanP2 : Rat := ((1485773137626662313379643911701814061112001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082P06AtanP3 : Rat := ((1811042963507514156888741097160027811092248992737292935255113249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082P06AtanP4 : Rat := ((2207521816492976831772206868274637605129157499591268588839875113726341474304666224001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082P06AtanP5 : Rat := ((2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082P06AtanP6 : Rat := ((3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082P06AtanH6_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 6 0 = q11EdgeS005G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P06AtanH5_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 5 1 = q11EdgeS005G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1218922941627838225249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH6)) = q11EdgeS005G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 5 0 q11EdgeS005G026082P06AtanH6 q11EdgeS005G026082P06AtanH5 q11EdgeS005G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5cee2a95e07e8eff : q11EdgeS005G026082P06AtanH4 = N3.frac (13287213709286270377740695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanH4_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 4 2 = q11EdgeS005G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH4 = N3.frac (13287213709286270377740695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cee2a95e07e8eff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1218922941627838225249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1218922941627838225249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH5) = N3.frac (-1218922941627838225249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1218922941627838225249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287213709286270377740695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH5)) = N3.frac (13287213709286270377740695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287213709286270377740695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287213709286270377740695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH5)) = q11EdgeS005G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 4 1 q11EdgeS005G026082P06AtanH5 q11EdgeS005G026082P06AtanH4 q11EdgeS005G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e29cd633bd5f272 : q11EdgeS005G026082P06AtanH3 = N3.frac (144575289468415462179550303037147429429455455098239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanH3_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 3 3 = q11EdgeS005G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH3 = N3.frac (144575289468415462179550303037147429429455455098239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e29cd633bd5f272
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH4 = N3.frac (13287213709286270377740695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cee2a95e07e8eff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1218922941627838225249 : Int) * (13287213709286270377740695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16196089620560960373499343109227073783123808055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH4) = N3.frac (-16196089620560960373499343109227073783123808055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16196089620560960373499343109227073783123808055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144575289468415462179550303037147429429455455098239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH4)) = N3.frac (144575289468415462179550303037147429429455455098239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144575289468415462179550303037147429429455455098239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144575289468415462179550303037147429429455455098239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH4)) = q11EdgeS005G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 3 2 q11EdgeS005G026082P06AtanH4 q11EdgeS005G026082P06AtanH3 q11EdgeS005G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ac7875825010284 : q11EdgeS005G026082P06AtanH2 = N3.frac (1223543885205792654426602757365590131865593817674956984421401702582259322213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanH2_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 2 4 = q11EdgeS005G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH2 = N3.frac (1223543885205792654426602757365590131865593817674956984421401702582259322213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ac7875825010284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH3 = N3.frac (144575289468415462179550303037147429429455455098239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e29cd633bd5f272
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1218922941627838225249 : Int) * (144575289468415462179550303037147429429455455098239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-176226137125537194924482129850479920570504571969390711374278982705236511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH3) = N3.frac (-176226137125537194924482129850479920570504571969390711374278982705236511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-176226137125537194924482129850479920570504571969390711374278982705236511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223543885205792654426602757365590131865593817674956984421401702582259322213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH3)) = N3.frac (1223543885205792654426602757365590131865593817674956984421401702582259322213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223543885205792654426602757365590131865593817674956984421401702582259322213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223543885205792654426602757365590131865593817674956984421401702582259322213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH3)) = q11EdgeS005G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 2 3 q11EdgeS005G026082P06AtanH3 q11EdgeS005G026082P06AtanH2 q11EdgeS005G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f37319976bbdfbb6 : q11EdgeS005G026082P06AtanH1 = N3.frac (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanH1_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 1 5 = q11EdgeS005G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH1 = N3.frac (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f37319976bbdfbb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH2 = N3.frac (1223543885205792654426602757365590131865593817674956984421401702582259322213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0ac7875825010284
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1218922941627838225249 : Int) * (1223543885205792654426602757365590131865593817674956984421401702582259322213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1491405711765798793971742348936253574650929304003818653393977627305524613538689221723895563156037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH2) = N3.frac (-1491405711765798793971742348936253574650929304003818653393977627305524613538689221723895563156037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1491405711765798793971742348936253574650929304003818653393977627305524613538689221723895563156037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH2)) = N3.frac (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH2)) = q11EdgeS005G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 1 4 q11EdgeS005G026082P06AtanH2 q11EdgeS005G026082P06AtanH1 q11EdgeS005G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_428edc40d3b223bf : q11EdgeS005G026082P06AtanH0 = N3.frac (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanH0_exact : hsum (-q11EdgeS005G026082P06AtanDown ^ 2) 0 6 = q11EdgeS005G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge8 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (-1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P06AtanH0 = N3.frac (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_428edc40d3b223bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P06AtanH1 = N3.frac (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f37319976bbdfbb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1218922941627838225249 : Int) * (2465573620776885346372278328276896438791472794017930130635439079407358258663101146054797314848589243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3005344250637361157509211829242163935602159776186429238957748198600186461929240168960148593115767254035472608476512396507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH1) = N3.frac (-3005344250637361157509211829242163935602159776186429238957748198600186461929240168960148593115767254035472608476512396507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3005344250637361157509211829242163935602159776186429238957748198600186461929240168960148593115767254035472608476512396507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH1)) = N3.frac (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P06AtanDown ^ 2)) * q11EdgeS005G026082P06AtanH1)) = q11EdgeS005G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P06AtanDown ^ 2) 0 5 q11EdgeS005G026082P06AtanH1 q11EdgeS005G026082P06AtanH0 q11EdgeS005G026082P06AtanH1_exact hBridge33
theorem q11EdgeS005G026082P06AtanP0_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b78471511f270e0a : q11EdgeS005G026082P06AtanP1 = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP1_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP1 = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78471511f270e0a
  have hBridge2 : q11EdgeS005G026082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP0 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1218922941627838225249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1218922941627838225249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP0 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 0 q11EdgeS005G026082P06AtanP0 q11EdgeS005G026082P06AtanP1 q11EdgeS005G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_44f93cd13ad94ad9 : q11EdgeS005G026082P06AtanP2 = N3.frac (1485773137626662313379643911701814061112001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP2_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP2 = N3.frac (1485773137626662313379643911701814061112001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44f93cd13ad94ad9
  have hBridge2 : q11EdgeS005G026082P06AtanP1 = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b78471511f270e0a
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1218922941627838225249 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1485773137626662313379643911701814061112001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP1 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (1485773137626662313379643911701814061112001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1485773137626662313379643911701814061112001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1485773137626662313379643911701814061112001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP1 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 1 q11EdgeS005G026082P06AtanP1 q11EdgeS005G026082P06AtanP2 q11EdgeS005G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b0968888eb173f7 : q11EdgeS005G026082P06AtanP3 = N3.frac (1811042963507514156888741097160027811092248992737292935255113249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP3_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP3 = N3.frac (1811042963507514156888741097160027811092248992737292935255113249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b0968888eb173f7
  have hBridge2 : q11EdgeS005G026082P06AtanP2 = N3.frac (1485773137626662313379643911701814061112001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44f93cd13ad94ad9
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1485773137626662313379643911701814061112001 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1811042963507514156888741097160027811092248992737292935255113249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP2 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (1811042963507514156888741097160027811092248992737292935255113249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1811042963507514156888741097160027811092248992737292935255113249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1811042963507514156888741097160027811092248992737292935255113249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP2 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 2 q11EdgeS005G026082P06AtanP2 q11EdgeS005G026082P06AtanP3 q11EdgeS005G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2be1e8fbf3ec763a : q11EdgeS005G026082P06AtanP4 = N3.frac (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP4_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP4 = N3.frac (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2be1e8fbf3ec763a
  have hBridge2 : q11EdgeS005G026082P06AtanP3 = N3.frac (1811042963507514156888741097160027811092248992737292935255113249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b0968888eb173f7
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1811042963507514156888741097160027811092248992737292935255113249 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP3 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP3 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 3 q11EdgeS005G026082P06AtanP3 q11EdgeS005G026082P06AtanP4 q11EdgeS005G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41d587782886d909 : q11EdgeS005G026082P06AtanP5 = N3.frac (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP5_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP5 = N3.frac (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41d587782886d909
  have hBridge2 : q11EdgeS005G026082P06AtanP4 = N3.frac (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2be1e8fbf3ec763a
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2207521816492976831772206868274637605129157499591268588839875113726341474304666224001 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP4 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP4 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 4 q11EdgeS005G026082P06AtanP4 q11EdgeS005G026082P06AtanP5 q11EdgeS005G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28ab23d309c9ded7 : q11EdgeS005G026082P06AtanP6 = N3.frac (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanP6_exact : (q11EdgeS005G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P06AtanP6 = N3.frac (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28ab23d309c9ded7
  have hBridge2 : q11EdgeS005G026082P06AtanP5 = N3.frac (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41d587782886d909
  have hBridge3 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34913076943 : Int) * (34913076943 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1218922941627838225249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P06AtanDown ^ 2) = (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanDown) := pow_two q11EdgeS005G026082P06AtanDown
  have hBridge10 : (q11EdgeS005G026082P06AtanDown ^ 2) = N3.frac (1218922941627838225249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2690798986267248205094039869270458060974866140976921310195600865409729498274467954071847485337102128001249 : Int) * (1218922941627838225249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P06AtanP5 * (q11EdgeS005G026082P06AtanDown ^ 2)) = N3.frac (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P06AtanP5 * (q11EdgeS005G026082P06AtanDown ^ 2)) = q11EdgeS005G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P06AtanDown ^ 2) 5 q11EdgeS005G026082P06AtanP5 q11EdgeS005G026082P06AtanP6 q11EdgeS005G026082P06AtanP5_exact hBridge19
def q11EdgeS005G026082P06AtanSeries : QI := ⟨((4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977 : Rat) / (45045 * 2 ^ 520)), ((4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G026082P06AtanShifted : QI := ⟨((9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P06AtanPositive : QI := ⟨((13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P06AtanValue : QI := ⟨((-984670524467 : Rat) / 1099511627776), ((-984670524465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a2e1cc1740ac6374 : q11EdgeS005G026082P06AtanSeries.lo = N3.frac (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd8fc9e182a68f91 : q11EdgeS005G026082P06AtanSeries.hi = N3.frac (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanSeries_exact : atser q11EdgeS005G026082P06AtanRatio = q11EdgeS005G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P06AtanRatio q11EdgeS005G026082P06AtanDown q11EdgeS005G026082P06AtanUp q11EdgeS005G026082P06AtanH0 q11EdgeS005G026082P06AtanP6 q11EdgeS005G026082P06AtanSeries
    q11EdgeS005G026082P06AtanDown_exact q11EdgeS005G026082P06AtanUp_exact q11EdgeS005G026082P06AtanH0_exact q11EdgeS005G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06AtanDown = N3.frac (34913076943) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P06AtanUp = N3.frac (2182067309) (68719476736) := by simp only [q11EdgeS005G026082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P06AtanH0 = N3.frac (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_428edc40d3b223bf
  have hBridge7 : q11EdgeS005G026082P06AtanP6 = N3.frac (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28ab23d309c9ded7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34913076943 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34913076943 : Int) * (8944490483320500902000250719161193980616828412377073042719276922214743823826425499222761000522561818671369018277093552151333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (312279684460099906120835655963365849865023780961949284669589241134607577090286030131021441508143863982747520566254540480668672209015019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) = N3.frac (312279684460099906120835655963365849865023780961949284669589241134607577090286030131021441508143863982747520566254540480668672209015019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34913076943 : Int) * (3279876615670079254170035695323625016771053525028655321295486802588506506437181985201314430304747670509290633290274399815336001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) = N3.frac (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat)) = N3.frac (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((312279684460099906120835655963365849865023780961949284669589241134607577090286030131021441508143863982747520566254540480668672209015019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) - ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat))) = N3.frac (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((312279684460099906120835655963365849865023780961949284669589241134607577090286030131021441508143863982747520566254540480668672209015019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (114510584646435916503746509835890225496207457134496819512215717177413579226697459445426978049965866358690875876412547374335970794310924943 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4907798655304012735756997210576475844617532104405209004722450991032500837749936135277001171556043527930755578490666691807512048190925849512200809518977403672967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) + ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat))) = N3.frac (4907798655304012735756997210576475844617532104405209004722450991032500837749936135277001171556043527930755578490666691807512048190925849512200809518977403672967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2182067309 : Int) * 1099511627776 - (34913076943 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P06AtanUp - q11EdgeS005G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4907798655304012735756997210576475844617532104405209004722450991032500837749936135277001171556043527930755578490666691807512048190925849512200809518977403672967 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) + ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P06AtanUp - q11EdgeS005G026082P06AtanDown)) = N3.frac (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P06AtanSeries.lo = N3.frac (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e1cc1740ac6374
  have hBridge52 : q11EdgeS005G026082P06AtanSeries.hi = N3.frac (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd8fc9e182a68f91
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) - ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat))) = q11EdgeS005G026082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanH0) + ((q11EdgeS005G026082P06AtanDown * q11EdgeS005G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P06AtanUp - q11EdgeS005G026082P06AtanDown)) = q11EdgeS005G026082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_30189bc31036e67b : q11EdgeS005G026082P06AtanShifted.lo = N3.frac (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00cddf3b4bdde56c : q11EdgeS005G026082P06AtanShifted.hi = N3.frac (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanShifted_exact : atanS q11EdgeS005G026082P06AtanReduced = q11EdgeS005G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P06AtanReduced q11EdgeS005G026082P06AtanRatio q11EdgeS005G026082P06AtanIndex q11EdgeS005G026082P06AtanSeries q11EdgeS005G026082P06AtanShifted
    q11EdgeS005G026082P06AtanIndex_exact q11EdgeS005G026082P06AtanRatio_exact q11EdgeS005G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P06AtanSeries.lo = N3.frac (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2e1cc1740ac6374
  have hBridge9 : q11EdgeS005G026082P06AtanSeries.hi = N3.frac (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd8fc9e182a68f91
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4907798655304012734963438858976674943246568791242489742033733313090437878530281215237525067515030133973946620604403237941784278367386896208052531914402693817977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082P06AtanSeries.lo) = N3.frac (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4907798655444631899205981080639059891833565280647654608058794616522951562996261005252137513914362716343250574331561095919875809519251303576674350330599244650887 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082P06AtanSeries.hi) = N3.frac (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P06AtanShifted.lo = N3.frac (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30189bc31036e67b
  have hBridge21 : q11EdgeS005G026082P06AtanShifted.hi = N3.frac (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00cddf3b4bdde56c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082P06AtanSeries.lo) = q11EdgeS005G026082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082P06AtanSeries.hi) = q11EdgeS005G026082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_05949c31aff78c82 : q11EdgeS005G026082P06AtanPositive.lo = N3.frac (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86028a276301545e : q11EdgeS005G026082P06AtanPositive.hi = N3.frac (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P06AtanPositive_exact : atanP q11EdgeS005G026082P06AtanMagnitude = q11EdgeS005G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P06AtanMagnitude q11EdgeS005G026082P06AtanReduced q11EdgeS005G026082P06AtanShifted q11EdgeS005G026082P06AtanPositive
    q11EdgeS005G026082P06AtanReduced_exact q11EdgeS005G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06AtanMagnitude = N3.frac (10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (10390129833480052405911 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082P06AtanShifted.lo = N3.frac (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30189bc31036e67b
  have hBridge24 : q11EdgeS005G026082P06AtanShifted.hi = N3.frac (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00cddf3b4bdde56c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9956460275590800593313793240319447816906620217788796298991202835020576334877765594062155967867138401872843781533917509948532752720912678281522386397051558671593800419811982551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P06AtanShifted.hi) = N3.frac (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9956460275577390104765785787644326833220871511910302461180589950501000140062218929511935588729392898370643244497598209469352637276235417406415298461516111651713629735742669609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P06AtanShifted.lo) = N3.frac (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082P06AtanPositive.lo = N3.frac (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05949c31aff78c82
  have hBridge46 : q11EdgeS005G026082P06AtanPositive.hi = N3.frac (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86028a276301545e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P06AtanShifted.hi) = q11EdgeS005G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P06AtanShifted.lo) = q11EdgeS005G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082P06AtanValue_exact : atanI q11EdgeS005G026082P06AtanArgument = q11EdgeS005G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P06AtanArgument q11EdgeS005G026082P06AtanMagnitude q11EdgeS005G026082P06AtanPositive q11EdgeS005G026082P06AtanValue
    q11EdgeS005G026082P06AtanMagnitude_exact q11EdgeS005G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06AtanArgument = N3.frac (-10390129833480052405911) (8320674243725000000000) := by simp only [q11EdgeS005G026082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10390129833480052405911 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P06AtanPositive.lo = N3.frac (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05949c31aff78c82
  have hBridge10 : q11EdgeS005G026082P06AtanPositive.hi = N3.frac (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86028a276301545e
  have hBridge11 : (-q11EdgeS005G026082P06AtanPositive.hi) = N3.frac (-13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-984670524467 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4003222885811598949185395241682051729237394781234204813981875465112521273512949679644080266631661339338683486779281738157050957503129102349628596906181048022387123960848318464 rfl
  have hInt14 : (-13204912702883106825280907780187412478975933366968423698612991696653621940843620152934615532400018735778392032154665061320307423526759649699993569177653536256814881759035063511 : Int) * 1099511627776 < ((-984670524467 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10741765107456572104289017747677868651922469315166780530245610502476513412391906852827609864250373936547485581873312601703968174607811650659089755620163143977612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P06AtanPositive.hi)) = N3.frac (-984670524467) 1099511627776 := root129_rdn_cert (-984670524467 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P06AtanPositive.lo) = N3.frac (-13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-984670524465 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4003223066295937657991853147854313833311771500279730813636257092034705705828426640981688461687322420457228783802947896559504493484147381444557243152646983856981350771029180415 rfl
  have hInt19 : (-13204912702869696336659175387545950640022812596143130258896579491652040819306936058546449979832748949613833044463935584461696462738819417125581385581563385471891119312334029609 : Int) * 1099511627776 ≤ (-984670524465 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10741764926972233395482559841505606547848092596121254530591228875554328980076429891490001669194712855428940284849646443301514638626793371564161109373697208143018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P06AtanPositive.lo)) = N3.frac (-984670524465) 1099511627776 := root129_rup_cert (-984670524465 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P06AtanValue.lo = N3.frac (-984670524467) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P06AtanValue.hi = N3.frac (-984670524465) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-984670524467 : Int) * 1099511627776 = (-984670524467 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P06AtanPositive.hi)) = q11EdgeS005G026082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-984670524465 : Int) * 1099511627776 = (-984670524465 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P06AtanPositive.lo)) = q11EdgeS005G026082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P06 : EV := ⟨⟨((9871715039 : Rat) / 68719476736), ((157947440629 : Rat) / 1099511627776)⟩, ⟨((16425559043 : Rat) / 137438953472), ((131404472347 : Rat) / 1099511627776)⟩, ⟨((-984670524467 : Rat) / 1099511627776), ((-984670524465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082P06AtU_exact : edge q11EdgeS005G026082P06U q11EdgeS005G026082Y = q11EdgeS005G026082P06 := by
  refine q11Edge082_exact q11EdgeS005G026082P06U q11EdgeS005G026082Y q11EdgeS005G026082P06LogArgument q11EdgeS005G026082P06AtanArgument q11EdgeS005G026082P06LogValue q11EdgeS005G026082P06AtanValue q11EdgeS005G026082P06
    q11EdgeS005G026082P06LogArgument_exact q11EdgeS005G026082P06AtanArgument_exact q11EdgeS005G026082P06LogValue_exact q11EdgeS005G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P06U = N3.frac (-10390129833480052405911) (11811754332707400805000) := by simp only [q11EdgeS005G026082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10390129833480052405911 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P06LogValue.lo = N3.frac (16425559043) (68719476736) := by simp only [q11EdgeS005G026082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P06LogValue.hi = N3.frac (131404472347) (549755813888) := by simp only [q11EdgeS005G026082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (16425559043 : Int) * (137438953472 : Int) = (16425559043 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) = N3.frac (16425559043) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (131404472347 : Int) * (1099511627776 : Int) = (131404472347 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) = N3.frac (131404472347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P06AtanValue.lo = N3.frac (-984670524467) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P06AtanValue.hi = N3.frac (-984670524465) (1099511627776) := by simp only [q11EdgeS005G026082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((131404472347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-968107155429 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-968107155429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10390129833480052405911 : Int) * (-968107155429 : Int) * (12987161233245334936227602759680000 : Int) = (10058759037628362982500345875340819 : Int) * 11811754332707400805000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (10058759037628362982500345875340819) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-984670524467 : Int) * (40584878853891671675711258624 : Int) = (-25603508348399232292873671875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.lo) = N3.frac (-25603508348399232292873671875) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10058759037628362982500345875340819 : Int) * 40584878853891671675711258624 + (-25603508348399232292873671875 : Int) * 12987161233245334936227602759680000) * (12987161233245334936227602759680000 : Int) = (1865636366140608648780770875340819 : Int) * 12987161233245334936227602759680000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.lo)) = N3.frac (1865636366140608648780770875340819) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((16425559043 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-121013394429 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-121013394429) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10390129833480052405911 : Int) * (-121013394429 : Int) * (1623395154155666867028450344960000 : Int) = (1257344879707441671500098254069819 : Int) * 11811754332707400805000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (1257344879707441671500098254069819) (1623395154155666867028450344960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-984670524465 : Int) * (40584878853891671675711258624 : Int) = (-25603508348347228078850390625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.hi) = N3.frac (-25603508348347228078850390625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1623395154155666867028450344960000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1257344879707441671500098254069819 : Int) * 40584878853891671675711258624 + (-25603508348347228078850390625 : Int) * 1623395154155666867028450344960000) * (1623395154155666867028450344960000 : Int) = (233204545773552548346082629069819 : Int) * 1623395154155666867028450344960000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.hi)) = N3.frac (233204545773552548346082629069819) (1623395154155666867028450344960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12987161233245334936227602759680000 : Nat) := by decide +kernel
  have hInt79 : (157947440624 : Int) * 12987161233245334936227602759680000 ≤ (1865636366140608648780770875340819 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1865636366140608648780770875340819 : Int) * 1099511627776 < ((157947440624 : Int)+1) * 12987161233245334936227602759680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.lo))) = N3.frac (157947440624) 1099511627776 := root129_rdn_cert (157947440624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1623395154155666867028450344960000 : Nat) := by decide +kernel
  have hInt83 : ((157947440629 : Int)-1) * 1623395154155666867028450344960000 < (233204545773552548346082629069819 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (233204545773552548346082629069819 : Int) * 1099511627776 ≤ (157947440629 : Int) * 1623395154155666867028450344960000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.hi))) = N3.frac (157947440629) 1099511627776 := root129_rup_cert (157947440629 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P06.g.lo = N3.frac (9871715039) (68719476736) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (157947440624 : Int) * 68719476736 = (9871715039 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.lo))) = q11EdgeS005G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P06.g.hi = N3.frac (157947440629) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (157947440629 : Int) * 1099511627776 = (157947440629 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P06AtanValue.hi))) = q11EdgeS005G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P06.l.lo = N3.frac (16425559043) (137438953472) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (16425559043 : Int) * 137438953472 = (16425559043 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.lo) = q11EdgeS005G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P06.l.hi = N3.frac (131404472347) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (131404472347 : Int) * 1099511627776 = (131404472347 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P06LogValue.hi) = q11EdgeS005G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P06.a.lo = N3.frac (-984670524467) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-984670524467 : Int) * 1099511627776 = (-984670524467 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P06AtanValue.lo = q11EdgeS005G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P06.a.hi = N3.frac (-984670524465) (1099511627776) := by simp only [q11EdgeS005G026082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-984670524465 : Int) * 1099511627776 = (-984670524465 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P06AtanValue.hi = q11EdgeS005G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P06_exact : edge (q11EdgeS005G026082X - pinnedEdge 6) q11EdgeS005G026082Y = q11EdgeS005G026082P06 := by
  rw [q11EdgeS005G026082P06U_exact]
  exact q11EdgeS005G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
