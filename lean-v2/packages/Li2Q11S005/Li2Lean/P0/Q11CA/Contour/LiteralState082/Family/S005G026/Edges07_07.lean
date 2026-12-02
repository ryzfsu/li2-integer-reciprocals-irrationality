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

def q11EdgeS005G026082P07U : Rat := ((-1483324890633559688317 : Rat) / 1476469291588425100625)
def q11EdgeS005G026082P07LogArgument : Rat := ((3282028041644758696330701139545334186292489 : Rat) / 2179961569003625863599038912795541375390625)
def q11EdgeS005G026082P07AtanArgument : Rat := ((-1483324890633559688317 : Rat) / 1040084280465625000000)
theorem q11EdgeS005G026082P07U_exact : q11EdgeS005G026082X - pinnedEdge 7 = q11EdgeS005G026082P07U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (36 : Int) * 11811754332707400805000) * (1476469291588425100625 : Int) = (-1483324890633559688317 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 7) = N3.frac (-1483324890633559688317) (1476469291588425100625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P07U = N3.frac (-1483324890633559688317) (1476469291588425100625) := by simp only [q11EdgeS005G026082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1483324890633559688317 : Int) * 1476469291588425100625 = (-1483324890633559688317 : Int) * 1476469291588425100625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 7) = q11EdgeS005G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P07LogArgument_exact : q11EdgeS005G026082P07U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P07LogArgument := by
  have hBridge1 : q11EdgeS005G026082P07U = N3.frac (-1483324890633559688317) (1476469291588425100625) := by simp only [q11EdgeS005G026082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1483324890633559688317 : Int) * (-1483324890633559688317 : Int) * (2179961569003625863599038912795541375390625 : Int) = (2200252731173061810363894498920334186292489 : Int) * 1476469291588425100625 * 1476469291588425100625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07U * q11EdgeS005G026082P07U) = N3.frac (2200252731173061810363894498920334186292489) (2179961569003625863599038912795541375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07U ^ 2) = (q11EdgeS005G026082P07U * q11EdgeS005G026082P07U) := pow_two q11EdgeS005G026082P07U
  have hBridge8 : (q11EdgeS005G026082P07U ^ 2) = N3.frac (2200252731173061810363894498920334186292489) (2179961569003625863599038912795541375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2200252731173061810363894498920334186292489 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 2179961569003625863599038912795541375390625) * (2179961569003625863599038912795541375390625 : Int) = (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P07U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P07LogArgument = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := by simp only [q11EdgeS005G026082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 = (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P07U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P07AtanArgument_exact : q11EdgeS005G026082P07U / q11EdgeS005G026082Y = q11EdgeS005G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P07U = N3.frac (-1483324890633559688317) (1476469291588425100625) := by simp only [q11EdgeS005G026082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1483324890633559688317 : Int) * 2362350866541480161 * (1040084280465625000000 : Int) = (-1483324890633559688317 : Int) * 1476469291588425100625 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07U / q11EdgeS005G026082Y) = N3.frac (-1483324890633559688317) (1040084280465625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P07AtanArgument = N3.frac (-1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1483324890633559688317 : Int) * 1040084280465625000000 = (-1483324890633559688317 : Int) * 1040084280465625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P07U / q11EdgeS005G026082Y) = q11EdgeS005G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P07LogK : Int := 1
def q11EdgeS005G026082P07LogDown : Rat := ((827681562323 : Rat) / 1099511627776)
def q11EdgeS005G026082P07LogUp : Rat := ((206920390581 : Rat) / 274877906944)
def q11EdgeS005G026082P07LogY : Rat := ((-271830065453 : Rat) / 1927193190099)
theorem q11EdgeS005G026082P07LogK_exact : logRed q11EdgeS005G026082P07LogArgument = q11EdgeS005G026082P07LogK := by
  have hBridge1 : q11EdgeS005G026082P07LogArgument = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := by simp only [q11EdgeS005G026082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2179961569003625863599038912795541375390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-679194052360876308353027218405838167148466 : Int) * 3282028041644758696330701139545334186292489 + (1022556524510468063495838713633987798173795 : Int) * 2179961569003625863599038912795541375390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P07LogArgument.num = (3282028041644758696330701139545334186292489 : Int) ∧ q11EdgeS005G026082P07LogArgument.den = (2179961569003625863599038912795541375390625 : Nat) := N3.canonical hInt2 (-679194052360876308353027218405838167148466) (1022556524510468063495838713633987798173795) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3282028041644758696330701139545334186292489 := by decide +kernel
  have hInt6 : (3282028041644758696330701139545334186292489 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 3282028041644758696330701139545334186292489 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2179961569003625863599038912795541375390625 := by decide +kernel
  have hInt9 : (2179961569003625863599038912795541375390625 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2179961569003625863599038912795541375390625 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4359923138007251727198077825591082750781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3282028041644758696330701139545334186292489 : Int) * 1 * (4359923138007251727198077825591082750781250 : Int) = (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P07LogArgument / pow2z (1 : Int)) = N3.frac (3282028041644758696330701139545334186292489) (4359923138007251727198077825591082750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4359923138007251727198077825591082750781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (3282028041644758696330701139545334186292489 : Int) * 3 ≤ (4 : Int) * 4359923138007251727198077825591082750781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4359923138007251727198077825591082750781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4359923138007251727198077825591082750781250 ≤ (3282028041644758696330701139545334186292489 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3282028041644758696330701139545334186292489 : Int) - (Nat.log2 2179961569003625863599038912795541375390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G026082P07LogDown_exact : rdn (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK) = q11EdgeS005G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogArgument = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := by simp only [q11EdgeS005G026082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4359923138007251727198077825591082750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3282028041644758696330701139545334186292489 : Int) * 1 * (4359923138007251727198077825591082750781250 : Int) = (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK) = N3.frac (3282028041644758696330701139545334186292489) (4359923138007251727198077825591082750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4359923138007251727198077825591082750781250 : Nat) := by decide +kernel
  have hInt17 : (827681562323 : Int) * 4359923138007251727198077825591082750781250 ≤ (3282028041644758696330701139545334186292489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3282028041644758696330701139545334186292489 : Int) * 1099511627776 < ((827681562323 : Int)+1) * 4359923138007251727198077825591082750781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK)) = N3.frac (827681562323) 1099511627776 := root129_rdn_cert (827681562323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P07LogDown = N3.frac (827681562323) (1099511627776) := by simp only [q11EdgeS005G026082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827681562323 : Int) * 1099511627776 = (827681562323 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK)) = q11EdgeS005G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P07LogUp_exact : rup (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK) = q11EdgeS005G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogArgument = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := by simp only [q11EdgeS005G026082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2179961569003625863599038912795541375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4359923138007251727198077825591082750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3282028041644758696330701139545334186292489 : Int) * 1 * (4359923138007251727198077825591082750781250 : Int) = (3282028041644758696330701139545334186292489 : Int) * 2179961569003625863599038912795541375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK) = N3.frac (3282028041644758696330701139545334186292489) (4359923138007251727198077825591082750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4359923138007251727198077825591082750781250 : Nat) := by decide +kernel
  have hInt17 : ((827681562324 : Int)-1) * 4359923138007251727198077825591082750781250 < (3282028041644758696330701139545334186292489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (3282028041644758696330701139545334186292489 : Int) * 1099511627776 ≤ (827681562324 : Int) * 4359923138007251727198077825591082750781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK)) = N3.frac (827681562324) 1099511627776 := root129_rup_cert (827681562324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P07LogUp = N3.frac (206920390581) (274877906944) := by simp only [q11EdgeS005G026082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (827681562324 : Int) * 274877906944 = (206920390581 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P07LogArgument / pow2z q11EdgeS005G026082P07LogK)) = q11EdgeS005G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P07LogY_exact : logCoordinate q11EdgeS005G026082P07LogDown = q11EdgeS005G026082P07LogY := by
  have hBridge1 : q11EdgeS005G026082P07LogDown = N3.frac (827681562323) (1099511627776) := by simp only [q11EdgeS005G026082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((827681562323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-271830065453 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P07LogDown - (1 : Rat)) = N3.frac (-271830065453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((827681562323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1927193190099 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P07LogDown + (1 : Rat)) = N3.frac (1927193190099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-271830065453 : Int) * 1099511627776 * (1927193190099 : Int) = (-271830065453 : Int) * 1099511627776 * (1927193190099 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P07LogDown - (1 : Rat)) / (q11EdgeS005G026082P07LogDown + (1 : Rat))) = N3.frac (-271830065453) (1927193190099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P07LogDown = ((q11EdgeS005G026082P07LogDown - (1 : Rat)) / (q11EdgeS005G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P07LogDown = N3.frac (-271830065453) (1927193190099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-271830065453 : Int) * 1927193190099 = (-271830065453 : Int) * 1927193190099 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P07LogDown = q11EdgeS005G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P07LogH0 : Rat := ((10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676 : Rat) / 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755)
def q11EdgeS005G026082P07LogH1 : Rat := ((915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569 : Rat) / 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755)
def q11EdgeS005G026082P07LogH2 : Rat := ((148218481780803723205128025558683489462028239838103361540830805307307026976 : Rat) / 730547534839020944582578562357889956604620669433623704453059674513908837755)
def q11EdgeS005G026082P07LogH3 : Rat := ((5708295004692979084422446815038886583442670513765 : Rat) / 39339421621568657339314253048005460453060935187751)
def q11EdgeS005G026082P07LogH4 : Rat := ((512590540394582768454132 : Rat) / 4539423279067062651991979)
def q11EdgeS005G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P07LogP1 : Rat := ((73891584484182264095209 : Rat) / 3714073591963960351629801)
def q11EdgeS005G026082P07LogP2 : Rat := ((5459966257583045111835104506474714355416753681 : Rat) / 13794342646524074651447854964885031587436951299601)
def q11EdgeS005G026082P07LogP3 : Rat := ((403445558002982039336956896469633136343521229942856243861787485214329 : Rat) / 51233203741957312996700314762761113839804566427812571481123665485391009401)
def q11EdgeS005G026082P07LogP4 : Rat := ((29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761 : Rat) / 190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201)
def q11EdgeS005G026082P07LogP5 : Rat := ((2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049 : Rat) / 706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001)
def q11EdgeS005G026082P07LogP6 : Rat := ((162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241 : Rat) / 2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801)
theorem q11EdgeS005G026082P07LogH6_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 6 0 = q11EdgeS005G026082P07LogH6 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P07LogH5_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 5 1 = q11EdgeS005G026082P07LogH5 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3714073591963960351629801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH6)) = q11EdgeS005G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 5 0 q11EdgeS005G026082P07LogH6 q11EdgeS005G026082P07LogH5 q11EdgeS005G026082P07LogH6_exact hBridge32
theorem q11EdgeS005G026082P07LogH4_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 4 2 = q11EdgeS005G026082P07LogH4 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH4 = N3.frac (512590540394582768454132) (4539423279067062651991979) := by simp only [q11EdgeS005G026082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40854809511603563867927811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (1 : Int) * (40854809511603563867927811 : Int) = (73891584484182264095209 : Int) * 3714073591963960351629801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH5) = N3.frac (73891584484182264095209) (40854809511603563867927811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40854809511603563867927811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4539423279067062651991979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40854809511603563867927811 + (73891584484182264095209 : Int) * 9) * (4539423279067062651991979 : Int) = (512590540394582768454132 : Int) * 9 * 40854809511603563867927811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH5)) = N3.frac (512590540394582768454132) (4539423279067062651991979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4539423279067062651991979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4539423279067062651991979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (512590540394582768454132 : Int) * 4539423279067062651991979 = (512590540394582768454132 : Int) * 4539423279067062651991979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH5)) = q11EdgeS005G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 4 1 q11EdgeS005G026082P07LogH5 q11EdgeS005G026082P07LogH4 q11EdgeS005G026082P07LogH5_exact hBridge32
theorem q11EdgeS005G026082P07LogH3_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 3 3 = q11EdgeS005G026082P07LogH3 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH3 = N3.frac (5708295004692979084422446815038886583442670513765) (39339421621568657339314253048005460453060935187751) := by simp only [q11EdgeS005G026082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH4 = N3.frac (512590540394582768454132) (4539423279067062651991979) := by simp only [q11EdgeS005G026082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4539423279067062651991979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5619917374509808191330607578286494350437276455393 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (512590540394582768454132 : Int) * (5619917374509808191330607578286494350437276455393 : Int) = (12625375740452984727405605250341747572199151196 : Int) * 3714073591963960351629801 * 4539423279067062651991979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH4) = N3.frac (12625375740452984727405605250341747572199151196) (5619917374509808191330607578286494350437276455393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5619917374509808191330607578286494350437276455393 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39339421621568657339314253048005460453060935187751 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5619917374509808191330607578286494350437276455393 + (12625375740452984727405605250341747572199151196 : Int) * 7) * (39339421621568657339314253048005460453060935187751 : Int) = (5708295004692979084422446815038886583442670513765 : Int) * 7 * 5619917374509808191330607578286494350437276455393 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH4)) = N3.frac (5708295004692979084422446815038886583442670513765) (39339421621568657339314253048005460453060935187751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39339421621568657339314253048005460453060935187751 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39339421621568657339314253048005460453060935187751 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5708295004692979084422446815038886583442670513765 : Int) * 39339421621568657339314253048005460453060935187751 = (5708295004692979084422446815038886583442670513765 : Int) * 39339421621568657339314253048005460453060935187751 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH4)) = q11EdgeS005G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 3 2 q11EdgeS005G026082P07LogH4 q11EdgeS005G026082P07LogH3 q11EdgeS005G026082P07LogH4_exact hBridge32
theorem q11EdgeS005G026082P07LogH2_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 2 4 = q11EdgeS005G026082P07LogH2 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH2 = N3.frac (148218481780803723205128025558683489462028239838103361540830805307307026976) (730547534839020944582578562357889956604620669433623704453059674513908837755) := by simp only [q11EdgeS005G026082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH3 = N3.frac (5708295004692979084422446815038886583442670513765) (39339421621568657339314253048005460453060935187751) := by simp only [q11EdgeS005G026082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39339421621568657339314253048005460453060935187751 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146109506967804188916515712471577991320924133886724740890611934902781767551 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (5708295004692979084422446815038886583442670513765 : Int) * (146109506967804188916515712471577991320924133886724740890611934902781767551 : Int) = (421794962599906857722462617421099628220821190275724130043774080905051885 : Int) * 3714073591963960351629801 * 39339421621568657339314253048005460453060935187751 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH3) = N3.frac (421794962599906857722462617421099628220821190275724130043774080905051885) (146109506967804188916515712471577991320924133886724740890611934902781767551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146109506967804188916515712471577991320924133886724740890611934902781767551 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (730547534839020944582578562357889956604620669433623704453059674513908837755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 146109506967804188916515712471577991320924133886724740890611934902781767551 + (421794962599906857722462617421099628220821190275724130043774080905051885 : Int) * 5) * (730547534839020944582578562357889956604620669433623704453059674513908837755 : Int) = (148218481780803723205128025558683489462028239838103361540830805307307026976 : Int) * 5 * 146109506967804188916515712471577991320924133886724740890611934902781767551 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH3)) = N3.frac (148218481780803723205128025558683489462028239838103361540830805307307026976) (730547534839020944582578562357889956604620669433623704453059674513908837755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (730547534839020944582578562357889956604620669433623704453059674513908837755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (730547534839020944582578562357889956604620669433623704453059674513908837755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (148218481780803723205128025558683489462028239838103361540830805307307026976 : Int) * 730547534839020944582578562357889956604620669433623704453059674513908837755 = (148218481780803723205128025558683489462028239838103361540830805307307026976 : Int) * 730547534839020944582578562357889956604620669433623704453059674513908837755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH3)) = q11EdgeS005G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 2 3 q11EdgeS005G026082P07LogH3 q11EdgeS005G026082P07LogH2 q11EdgeS005G026082P07LogH3_exact hBridge32
theorem q11EdgeS005G026082P07LogH1_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 1 5 = q11EdgeS005G026082P07LogH1 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH1 = N3.frac (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569) (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755) := by simp only [q11EdgeS005G026082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH2 = N3.frac (148218481780803723205128025558683489462028239838103361540830805307307026976) (730547534839020944582578562357889956604620669433623704453059674513908837755) := by simp only [q11EdgeS005G026082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (730547534839020944582578562357889956604620669433623704453059674513908837755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (148218481780803723205128025558683489462028239838103361540830805307307026976 : Int) * (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) = (10952098468623487990108498604280373498486845466931032484914794623748493701163462190852148395357984 : Int) * 3714073591963960351629801 * 730547534839020944582578562357889956604620669433623704453059674513908837755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH2) = N3.frac (10952098468623487990108498604280373498486845466931032484914794623748493701163462190852148395357984) (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 + (10952098468623487990108498604280373498486845466931032484914794623748493701163462190852148395357984 : Int) * 3) * (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) = (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569 : Int) * 3 * 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH2)) = N3.frac (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569) (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569 : Int) * 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 = (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569 : Int) * 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH2)) = q11EdgeS005G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 1 4 q11EdgeS005G026082P07LogH2 q11EdgeS005G026082P07LogH1 q11EdgeS005G026082P07LogH2_exact hBridge32
theorem q11EdgeS005G026082P07LogH0_exact : hsum (q11EdgeS005G026082P07LogY ^ 2) 0 6 = q11EdgeS005G026082P07LogH0 := by
  have hBridge1 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge8 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P07LogH0 = N3.frac (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676) (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755) := by simp only [q11EdgeS005G026082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P07LogH1 = N3.frac (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569) (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755) := by simp only [q11EdgeS005G026082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (73891584484182264095209 : Int) * (915387867408616483035353993058117036059819248218827395628026666568955789049151456156800865706003569 : Int) * (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) = (67639459940419217347180339879671526985477571426061522805138711831087979260890571906420839380065125166988916053503109800921 : Int) * 3714073591963960351629801 * 2713307306819978985135736483361509987683997208255689089429335615835621886043963981897846151931936755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH1) = N3.frac (67639459940419217347180339879671526985477571426061522805138711831087979260890571906420839380065125166988916053503109800921) (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 + (67639459940419217347180339879671526985477571426061522805138711831087979260890571906420839380065125166988916053503109800921 : Int) * 1) * (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) = (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676 : Int) * 1 * 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH1)) = N3.frac (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676) (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676 : Int) * 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 = (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676 : Int) * 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P07LogY ^ 2) * q11EdgeS005G026082P07LogH1)) = q11EdgeS005G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 0 5 q11EdgeS005G026082P07LogH1 q11EdgeS005G026082P07LogH0 q11EdgeS005G026082P07LogH1_exact hBridge32
theorem q11EdgeS005G026082P07LogP0_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P07LogP0 := by
  have hBridge1 : q11EdgeS005G026082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P07LogP1_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P07LogP1 := by
  have hBridge1 : q11EdgeS005G026082P07LogP1 = N3.frac (73891584484182264095209) (3714073591963960351629801) := by simp only [q11EdgeS005G026082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (73891584484182264095209 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP0 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73891584484182264095209 : Int) * 3714073591963960351629801 = (73891584484182264095209 : Int) * 3714073591963960351629801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP0 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 0 q11EdgeS005G026082P07LogP0 q11EdgeS005G026082P07LogP1 q11EdgeS005G026082P07LogP0_exact hBridge19
theorem q11EdgeS005G026082P07LogP2_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P07LogP2 := by
  have hBridge1 : q11EdgeS005G026082P07LogP2 = N3.frac (5459966257583045111835104506474714355416753681) (13794342646524074651447854964885031587436951299601) := by simp only [q11EdgeS005G026082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP1 = N3.frac (73891584484182264095209) (3714073591963960351629801) := by simp only [q11EdgeS005G026082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13794342646524074651447854964885031587436951299601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (73891584484182264095209 : Int) * (73891584484182264095209 : Int) * (13794342646524074651447854964885031587436951299601 : Int) = (5459966257583045111835104506474714355416753681 : Int) * 3714073591963960351629801 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP1 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (5459966257583045111835104506474714355416753681) (13794342646524074651447854964885031587436951299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13794342646524074651447854964885031587436951299601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13794342646524074651447854964885031587436951299601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5459966257583045111835104506474714355416753681 : Int) * 13794342646524074651447854964885031587436951299601 = (5459966257583045111835104506474714355416753681 : Int) * 13794342646524074651447854964885031587436951299601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP1 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 1 q11EdgeS005G026082P07LogP1 q11EdgeS005G026082P07LogP2 q11EdgeS005G026082P07LogP1_exact hBridge19
theorem q11EdgeS005G026082P07LogP3_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P07LogP3 := by
  have hBridge1 : q11EdgeS005G026082P07LogP3 = N3.frac (403445558002982039336956896469633136343521229942856243861787485214329) (51233203741957312996700314762761113839804566427812571481123665485391009401) := by simp only [q11EdgeS005G026082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP2 = N3.frac (5459966257583045111835104506474714355416753681) (13794342646524074651447854964885031587436951299601) := by simp only [q11EdgeS005G026082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (13794342646524074651447854964885031587436951299601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51233203741957312996700314762761113839804566427812571481123665485391009401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5459966257583045111835104506474714355416753681 : Int) * (73891584484182264095209 : Int) * (51233203741957312996700314762761113839804566427812571481123665485391009401 : Int) = (403445558002982039336956896469633136343521229942856243861787485214329 : Int) * 13794342646524074651447854964885031587436951299601 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP2 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (403445558002982039336956896469633136343521229942856243861787485214329) (51233203741957312996700314762761113839804566427812571481123665485391009401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51233203741957312996700314762761113839804566427812571481123665485391009401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51233203741957312996700314762761113839804566427812571481123665485391009401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (403445558002982039336956896469633136343521229942856243861787485214329 : Int) * 51233203741957312996700314762761113839804566427812571481123665485391009401 = (403445558002982039336956896469633136343521229942856243861787485214329 : Int) * 51233203741957312996700314762761113839804566427812571481123665485391009401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP2 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 2 q11EdgeS005G026082P07LogP2 q11EdgeS005G026082P07LogP3 q11EdgeS005G026082P07LogP2_exact hBridge19
theorem q11EdgeS005G026082P07LogP4_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P07LogP4 := by
  have hBridge1 : q11EdgeS005G026082P07LogP4 = N3.frac (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761) (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201) := by simp only [q11EdgeS005G026082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP3 = N3.frac (403445558002982039336956896469633136343521229942856243861787485214329) (51233203741957312996700314762761113839804566427812571481123665485391009401) := by simp only [q11EdgeS005G026082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (51233203741957312996700314762761113839804566427812571481123665485391009401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (403445558002982039336956896469633136343521229942856243861787485214329 : Int) * (73891584484182264095209 : Int) * (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 : Int) = (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761 : Int) * 51233203741957312996700314762761113839804566427812571481123665485391009401 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP3 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761) (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761 : Int) * 190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 = (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761 : Int) * 190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP3 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 3 q11EdgeS005G026082P07LogP3 q11EdgeS005G026082P07LogP4 q11EdgeS005G026082P07LogP3_exact hBridge19
theorem q11EdgeS005G026082P07LogP5_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P07LogP5 := by
  have hBridge1 : q11EdgeS005G026082P07LogP5 = N3.frac (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049) (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001) := by simp only [q11EdgeS005G026082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP4 = N3.frac (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761) (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201) := by simp only [q11EdgeS005G026082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29811231533945403323196865509275966329623660178309969467164793915029117106913265140627049761 : Int) * (73891584484182264095209 : Int) * (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 : Int) = (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049 : Int) * 190283889049712811944584117014963038097319284734814559518420939292368288112174097431797002862759201 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP4 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049) (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049 : Int) * 706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 = (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049 : Int) * 706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP4 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 4 q11EdgeS005G026082P07LogP4 q11EdgeS005G026082P07LogP5 q11EdgeS005G026082P07LogP4_exact hBridge19
theorem q11EdgeS005G026082P07LogP6_exact : (q11EdgeS005G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P07LogP6 := by
  have hBridge1 : q11EdgeS005G026082P07LogP6 = N3.frac (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241) (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801) := by simp only [q11EdgeS005G026082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P07LogP5 = N3.frac (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049) (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001) := by simp only [q11EdgeS005G026082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge10 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge9.trans hBridge8
  have hInt11 : (706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2202799133468045200642056112849357810209559120990655618298346383714500331022832922455317438140299817695599684695049 : Int) * (73891584484182264095209 : Int) * (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 : Int) = (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241 : Int) * 706728367295738565575576426742024448300660307265043200018435456205757670728587113482851482560323942003337339424408158549001 * 3714073591963960351629801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P07LogP5 * (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241) (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241 : Int) * 2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 = (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241 : Int) * 2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P07LogP5 * (q11EdgeS005G026082P07LogY ^ 2)) = q11EdgeS005G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07LogY ^ 2) 5 q11EdgeS005G026082P07LogP5 q11EdgeS005G026082P07LogP6 q11EdgeS005G026082P07LogP5_exact hBridge19
def q11EdgeS005G026082P07LogPositive : QI := ⟨((224934949121 : Rat) / 549755813888), ((449869898283 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P07LogPositive_exact : logPos q11EdgeS005G026082P07LogArgument q11EdgeS005G026082P07LogK = q11EdgeS005G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P07LogArgument q11EdgeS005G026082P07LogK q11EdgeS005G026082P07LogDown q11EdgeS005G026082P07LogUp q11EdgeS005G026082P07LogY q11EdgeS005G026082P07LogH0 q11EdgeS005G026082P07LogP6 q11EdgeS005G026082P07LogPositive
    q11EdgeS005G026082P07LogDown_exact q11EdgeS005G026082P07LogUp_exact q11EdgeS005G026082P07LogY_exact q11EdgeS005G026082P07LogH0_exact q11EdgeS005G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07LogDown = N3.frac (827681562323) (1099511627776) := by simp only [q11EdgeS005G026082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P07LogUp = N3.frac (206920390581) (274877906944) := by simp only [q11EdgeS005G026082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P07LogY = N3.frac (-271830065453) (1927193190099) := by simp only [q11EdgeS005G026082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P07LogH0 = N3.frac (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676) (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755) := by simp only [q11EdgeS005G026082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P07LogP6 = N3.frac (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241) (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801) := by simp only [q11EdgeS005G026082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (827681562323 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1927193190099 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-271830065453 : Int) * 1 < (0 : Int) * 1927193190099 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082P07LogY) = N3.frac (271830065453) (1927193190099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-271830065453) (1927193190099))
  have hInt18 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-271830065453 : Int) * (10145062475083358022776696054534464586087485656501677523068014661431706617427780893791525312925425038918280607845989815036676 : Int) * (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) = (-2757732996626683392962421953307190365880471779191049676099877342787744444504886910859893167149224595237001289948996036764991000675554228 : Int) * 1927193190099 * 10077423015142938805429515714654793059102008085075616000262875949600618638166890321885104473545359913751291691792486705235755 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0) = N3.frac (-2757732996626683392962421953307190365880471779191049676099877342787744444504886910859893167149224595237001289948996036764991000675554228) (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2757732996626683392962421953307190365880471779191049676099877342787744444504886910859893167149224595237001289948996036764991000675554228 : Int) * (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) = (-5515465993253366785924843906614380731760943558382099352199754685575488889009773821719786334298449190474002579897992073529982001351108456 : Int) * 1 * 19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) = N3.frac (-5515465993253366785924843906614380731760943558382099352199754685575488889009773821719786334298449190474002579897992073529982001351108456) (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5058576019560933372750416810157605919500579466904793062048956735132849595274856599687917300550397803291597511668964586612348918626176059309852545844852932691299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (271830065453 : Int) * (162768318272337545048561942794885899821526771333268350229911673335748743513468225558031116831513703515937723870560251083931324791066920241 : Int) * (5058576019560933372750416810157605919500579466904793062048956735132849595274856599687917300550397803291597511668964586612348918626176059309852545844852932691299 : Int) = (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 1927193190099 * 2624841165664908818689625422092391786997458557848081989549784896327607348248477088179892369182037457667944438595612766352387979721581337321670378801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) = N3.frac (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173) (5058576019560933372750416810157605919500579466904793062048956735132849595274856599687917300550397803291597511668964586612348918626176059309852545844852932691299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1927193190099 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-271830065453 : Int) * (-271830065453 : Int) * (3714073591963960351629801 : Int) = (73891584484182264095209 : Int) * 1927193190099 * 1927193190099 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) = N3.frac (73891584484182264095209) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082P07LogY ^ 2) = (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogY) := pow_two q11EdgeS005G026082P07LogY
  have hBridge39 : (q11EdgeS005G026082P07LogY ^ 2) = N3.frac (73891584484182264095209) (3714073591963960351629801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3714073591963960351629801 - (73891584484182264095209 : Int) * 1) * (3714073591963960351629801 : Int) = (3640182007479778087534592 : Int) * 1 * 3714073591963960351629801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2)) = N3.frac (3640182007479778087534592) (3714073591963960351629801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5058576019560933372750416810157605919500579466904793062048956735132849595274856599687917300550397803291597511668964586612348918626176059309852545844852932691299 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3714073591963960351629801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4957935526564834390321014105972529793492277881035055566244552518471891021421325921430248890001831293918704089848692267775059449907501417098184290125042688196608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3640182007479778087534592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 3714073591963960351629801 * (4957935526564834390321014105972529793492277881035055566244552518471891021421325921430248890001831293918704089848692267775059449907501417098184290125042688196608 : Int) = (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 5058576019560933372750416810157605919500579466904793062048956735132849595274856599687917300550397803291597511668964586612348918626176059309852545844852932691299 * (3640182007479778087534592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))) = N3.frac (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173) (4957935526564834390321014105972529793492277881035055566244552518471891021421325921430248890001831293918704089848692267775059449907501417098184290125042688196608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4957935526564834390321014105972529793492277881035055566244552518471891021421325921430248890001831293918704089848692267775059449907501417098184290125042688196608 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * (2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 : Int) = (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 1 * 4957935526564834390321014105972529793492277881035055566244552518471891021421325921430248890001831293918704089848692267775059449907501417098184290125042688196608 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2)))) = N3.frac (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173) (2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((206920390581 : Int) * 1099511627776 - (827681562323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (827681562323 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (827681562323 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (827681562323 : Int) = (1 : Int) * 1099511627776 * (827681562323 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) / q11EdgeS005G026082P07LogDown) = N3.frac (1) (827681562323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-5515465993253366785924843906614380731760943558382099352199754685575488889009773821719786334298449190474002579897992073529982001351108456 : Int) * 2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 - (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745) * (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) = (-3520046116654357782495012521809084498902841762436232275337691360582577083525852277174940067268886875799919092885212151839805803243766900077582145713670653191441 : Int) * 19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 * 2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) = N3.frac (-3520046116654357782495012521809084498902841762436232275337691360582577083525852277174940067268886875799919092885212151839805803243766900077582145713670653191441) (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-3520046116654357782495012521809084498902841762436232275337691360582577083525852277174940067268886875799919092885212151839805803243766900077582145713670653191441 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520) * (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Int) = (483646532291092794969536835997369093368060084095148083650340444939673528194813816413204926512958562801105850589023838852442353088939235189104809418062139041299163443570880959 : Int) * 12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogK : Rat) * L2.lo)) = N3.frac (483646532291092794969536835997369093368060084095148083650340444939673528194813816413204926512958562801105850589023838852442353088939235189104809418062139041299163443570880959) (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-5515465993253366785924843906614380731760943558382099352199754685575488889009773821719786334298449190474002579897992073529982001351108456 : Int) * 2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 + (44245322609644250749859928973458675902152423269914099719410217761265335794028576940475365938121059999803787708406233551925166214512722478814160534173 : Int) * 19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745) * (160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760 : Int) = (-45714884626128630602578831354681626093094220823567636917383770953097076700171414535514990881352379434009201206326938633191473606811886206914998973058818803243 : Int) * 19421141008530403420909648652018222440111482009733766591184138723911120178272766356992403445721778124761467333587437148983340564326789745 * 2478967763282417195160507052986264896746138940517527783122276259235945510710662960715124445000915646959352044924346133887529724953750708549092145062521344098304 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) = N3.frac (-45714884626128630602578831354681626093094220823567636917383770953097076700171414535514990881352379434009201206326938633191473606811886206914998973058818803243) (160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (827681562323 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45714884626128630602578831354681626093094220823567636917383770953097076700171414535514990881352379434009201206326938633191473606811886206914998973058818803243 : Int) * 827681562323 + (1 : Int) * 160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760) * (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) = (-3520046116196929184974777151076548096962329559299019530716352621396559528882254425665570487125865796422050162619964432586620759094199012841558655631672028191471 : Int) * 160971932680676441244188769674432785502996035098540765137810146703632825370822270176306782142916600451905976943139359343346086035957838217473515913150736629760 * 827681562323 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) / q11EdgeS005G026082P07LogDown)) = N3.frac (-3520046116196929184974777151076548096962329559299019530716352621396559528882254425665570487125865796422050162619964432586620759094199012841558655631672028191471) (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-3520046116196929184974777151076548096962329559299019530716352621396559528882254425665570487125865796422050162619964432586620759094199012841558655631672028191471 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520) * (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Int) = (483646532334716585475196913049385207404268688755386737701650930196689251762701049461219501297864415517689536701451769444786809225088605182835463057547248231545312575852432961 : Int) * 12394838816412085975802535264931324483730694702587638915611381296179727553553314803575622225004578234796760224621730669437648624768753542745460725312606720491520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) / q11EdgeS005G026082P07LogDown)) + ((q11EdgeS005G026082P07LogK : Rat) * L2.hi)) = N3.frac (483646532334716585475196913049385207404268688755386737701650930196689251762701049461219501297864415517689536701451769444786809225088605182835463057547248231545312575852432961) (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (449869898242 : Int) * 1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 ≤ (483646532291092794969536835997369093368060084095148083650340444939673528194813816413204926512958562801105850589023838852442353088939235189104809418062139041299163443570880959 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (483646532291092794969536835997369093368060084095148083650340444939673528194813816413204926512958562801105850589023838852442353088939235189104809418062139041299163443570880959 : Int) * 1099511627776 < ((449869898242 : Int)+1) * 1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogK : Rat) * L2.lo))) = N3.frac (449869898242) 1099511627776 := root129_rdn_cert (449869898242 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((449869898283 : Int)-1) * 1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 < (483646532334716585475196913049385207404268688755386737701650930196689251762701049461219501297864415517689536701451769444786809225088605182835463057547248231545312575852432961 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (483646532334716585475196913049385207404268688755386737701650930196689251762701049461219501297864415517689536701451769444786809225088605182835463057547248231545312575852432961 : Int) * 1099511627776 ≤ (449869898283 : Int) * 1182063943520744893627408529751903961537427397021068469582689408891651873927432518346369001865823577384639761411831919616474974133372644686266014605770752000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) / q11EdgeS005G026082P07LogDown)) + ((q11EdgeS005G026082P07LogK : Rat) * L2.hi))) = N3.frac (449869898283) 1099511627776 := root129_rup_cert (449869898283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082P07LogPositive.lo = N3.frac (224934949121) (549755813888) := by simp only [q11EdgeS005G026082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082P07LogPositive.hi = N3.frac (449869898283) (1099511627776) := by simp only [q11EdgeS005G026082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (449869898242 : Int) * 549755813888 = (224934949121 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogK : Rat) * L2.lo))) = q11EdgeS005G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (449869898283 : Int) * 1099511627776 = (449869898283 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082P07LogY * q11EdgeS005G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P07LogY) * q11EdgeS005G026082P07LogP6) / ((1 : Rat) - (q11EdgeS005G026082P07LogY ^ 2))))) + ((q11EdgeS005G026082P07LogUp - q11EdgeS005G026082P07LogDown) / q11EdgeS005G026082P07LogDown)) + ((q11EdgeS005G026082P07LogK : Rat) * L2.hi))) = q11EdgeS005G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082P07LogValue : QI := ⟨((224934949121 : Rat) / 549755813888), ((449869898283 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P07LogValue_exact : logI q11EdgeS005G026082P07LogArgument = q11EdgeS005G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P07LogArgument q11EdgeS005G026082P07LogK q11EdgeS005G026082P07LogPositive q11EdgeS005G026082P07LogValue q11EdgeS005G026082P07LogK_exact q11EdgeS005G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07LogArgument = N3.frac (3282028041644758696330701139545334186292489) (2179961569003625863599038912795541375390625) := by simp only [q11EdgeS005G026082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2179961569003625863599038912795541375390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2179961569003625863599038912795541375390625 < (3282028041644758696330701139545334186292489 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P07LogPositive.lo = N3.frac (224934949121) (549755813888) := by simp only [q11EdgeS005G026082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P07LogPositive.hi = N3.frac (449869898283) (1099511627776) := by simp only [q11EdgeS005G026082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P07LogValue.lo = N3.frac (224934949121) (549755813888) := by simp only [q11EdgeS005G026082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P07LogValue.hi = N3.frac (449869898283) (1099511627776) := by simp only [q11EdgeS005G026082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (224934949121 : Int) * 549755813888 = (224934949121 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P07LogPositive.lo = q11EdgeS005G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (449869898283 : Int) * 1099511627776 = (449869898283 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P07LogPositive.hi = q11EdgeS005G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P07AtanMagnitude : Rat := ((1483324890633559688317 : Rat) / 1040084280465625000000)
def q11EdgeS005G026082P07AtanReduced : Rat := ((1040084280465625000000 : Rat) / 1483324890633559688317)
def q11EdgeS005G026082P07AtanRatio : Rat := ((-289637550038179064951 : Rat) / 9053552403931113753268)
def q11EdgeS005G026082P07AtanDown : Rat := ((-35175126835 : Rat) / 1099511627776)
def q11EdgeS005G026082P07AtanUp : Rat := ((-17587563417 : Rat) / 549755813888)
def q11EdgeS005G026082P07AtanIndex : Nat := 3
theorem q11EdgeS005G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P07AtanArgument = q11EdgeS005G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P07AtanArgument = N3.frac (-1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1040084280465625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1483324890633559688317 : Int) * 1 < (0 : Int) * 1040084280465625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P07AtanArgument) = N3.frac (1483324890633559688317) (1040084280465625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1483324890633559688317) (1040084280465625000000))
  have hBridge8 : q11EdgeS005G026082P07AtanMagnitude = N3.frac (1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1483324890633559688317 : Int) * 1040084280465625000000 = (1483324890633559688317 : Int) * 1040084280465625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P07AtanArgument) = q11EdgeS005G026082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P07AtanMagnitude = q11EdgeS005G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P07AtanMagnitude = N3.frac (1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1040084280465625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1040084280465625000000 < (1483324890633559688317 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1040084280465625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1040084280465625000000 * (1483324890633559688317 : Int) = (1040084280465625000000 : Int) * 1 * (1483324890633559688317 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082P07AtanMagnitude) = N3.frac (1040084280465625000000) (1483324890633559688317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082P07AtanReduced = N3.frac (1040084280465625000000) (1483324890633559688317) := by simp only [q11EdgeS005G026082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1040084280465625000000 : Int) * 1483324890633559688317 = (1040084280465625000000 : Int) * 1483324890633559688317 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082P07AtanMagnitude) = q11EdgeS005G026082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082P07AtanIndex_exact : atIdx q11EdgeS005G026082P07AtanReduced = q11EdgeS005G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P07AtanReduced = N3.frac (1040084280465625000000) (1483324890633559688317) := by simp only [q11EdgeS005G026082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1483324890633559688317 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1483324890633559688317 ≤ (1040084280465625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1483324890633559688317 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1483324890633559688317 ≤ (1040084280465625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1483324890633559688317 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1483324890633559688317 ≤ (1040084280465625000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082P07AtanIndex]
theorem q11EdgeS005G026082P07AtanRatio_exact : (q11EdgeS005G026082P07AtanReduced - (q11EdgeS005G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P07AtanReduced * ((q11EdgeS005G026082P07AtanIndex : Rat) / 4)) = q11EdgeS005G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P07AtanReduced = N3.frac (1040084280465625000000) (1483324890633559688317) := by simp only [q11EdgeS005G026082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5933299562534238753268 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1040084280465625000000 : Int) * 4 - (3 : Int) * 1483324890633559688317) * (5933299562534238753268 : Int) = (-289637550038179064951 : Int) * 1483324890633559688317 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P07AtanReduced - ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-289637550038179064951) (5933299562534238753268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1040084280465625000000 : Int) * (3 : Int) * (1483324890633559688317 : Int) = (780063210349218750000 : Int) * 1483324890633559688317 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P07AtanReduced * ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (780063210349218750000) (1483324890633559688317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1483324890633559688317 + (780063210349218750000 : Int) * 1) * (1483324890633559688317 : Int) = (2263388100982778438317 : Int) * 1 * 1483324890633559688317 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P07AtanReduced * ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2263388100982778438317) (1483324890633559688317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5933299562534238753268 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1483324890633559688317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9053552403931113753268 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2263388100982778438317 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-289637550038179064951 : Int) * 1483324890633559688317 * (9053552403931113753268 : Int) = (-289637550038179064951 : Int) * 5933299562534238753268 * (2263388100982778438317 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P07AtanReduced - ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P07AtanReduced * ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-289637550038179064951) (9053552403931113753268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P07AtanRatio = N3.frac (-289637550038179064951) (9053552403931113753268) := by simp only [q11EdgeS005G026082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9053552403931113753268 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9053552403931113753268 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-289637550038179064951 : Int) * 9053552403931113753268 = (-289637550038179064951 : Int) * 9053552403931113753268 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P07AtanReduced - ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P07AtanReduced * ((q11EdgeS005G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P07AtanDown_exact : rdn q11EdgeS005G026082P07AtanRatio = q11EdgeS005G026082P07AtanDown := by
  have hBridge1 : q11EdgeS005G026082P07AtanRatio = N3.frac (-289637550038179064951) (9053552403931113753268) := by simp only [q11EdgeS005G026082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9053552403931113753268 : Nat) := by decide +kernel
  have hInt3 : (-35175126835 : Int) * 9053552403931113753268 ≤ (-289637550038179064951 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-289637550038179064951 : Int) * 1099511627776 < ((-35175126835 : Int)+1) * 9053552403931113753268 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P07AtanRatio) = N3.frac (-35175126835) 1099511627776 := root129_rdn_cert (-35175126835 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35175126835 : Int) * 1099511627776 = (-35175126835 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P07AtanRatio) = q11EdgeS005G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P07AtanUp_exact : rup q11EdgeS005G026082P07AtanRatio = q11EdgeS005G026082P07AtanUp := by
  have hBridge1 : q11EdgeS005G026082P07AtanRatio = N3.frac (-289637550038179064951) (9053552403931113753268) := by simp only [q11EdgeS005G026082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9053552403931113753268 : Nat) := by decide +kernel
  have hInt3 : ((-35175126834 : Int)-1) * 9053552403931113753268 < (-289637550038179064951 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-289637550038179064951 : Int) * 1099511627776 ≤ (-35175126834 : Int) * 9053552403931113753268 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P07AtanRatio) = N3.frac (-35175126834) 1099511627776 := root129_rup_cert (-35175126834 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P07AtanUp = N3.frac (-17587563417) (549755813888) := by simp only [q11EdgeS005G026082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35175126834 : Int) * 549755813888 = (-17587563417 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P07AtanRatio) = q11EdgeS005G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P07AtanH0 : Rat := ((1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G026082P07AtanH1 : Rat := ((493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G026082P07AtanH2 : Rat := ((1223530618978103318250870849011804372855704626560848103180958728332990940893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G026082P07AtanH3 : Rat := ((144573582612923794420447332750461213878154250810799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G026082P07AtanH4 : Rat := ((13287048409830195887712911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P07AtanP1 : Rat := ((1237289547858337117225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082P07AtanP2 : Rat := ((1530885425239488295625954900956123391700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082P07AtanP3 : Rat := ((1894148535617484622508670459748142484767909214110578952730765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082P07AtanP4 : Rat := ((2343610185210688907521085862903920499057676811588239908362173043782106783129625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082P07AtanP5 : Rat := ((2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082P07AtanP6 : Rat := ((3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082P07AtanH6_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 6 0 = q11EdgeS005G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P07AtanH5_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 5 1 = q11EdgeS005G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1237289547858337117225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH6)) = q11EdgeS005G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 5 0 q11EdgeS005G026082P07AtanH6 q11EdgeS005G026082P07AtanH5 q11EdgeS005G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1bc7e6319b1a2dac : q11EdgeS005G026082P07AtanH4 = N3.frac (13287048409830195887712911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanH4_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 4 2 = q11EdgeS005G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH4 = N3.frac (13287048409830195887712911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bc7e6319b1a2dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1237289547858337117225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1237289547858337117225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH5) = N3.frac (-1237289547858337117225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1237289547858337117225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287048409830195887712911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH5)) = N3.frac (13287048409830195887712911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287048409830195887712911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287048409830195887712911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH5)) = q11EdgeS005G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 4 1 q11EdgeS005G026082P07AtanH5 q11EdgeS005G026082P07AtanH4 q11EdgeS005G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e62459471ee567d : q11EdgeS005G026082P07AtanH3 = N3.frac (144573582612923794420447332750461213878154250810799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanH3_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 3 3 = q11EdgeS005G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH3 = N3.frac (144573582612923794420447332750461213878154250810799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e62459471ee567d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH4 = N3.frac (13287048409830195887712911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bc7e6319b1a2dac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1237289547858337117225 : Int) * (13287048409830195887712911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16439926119370640245352241207257866826152991975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH4) = N3.frac (-16439926119370640245352241207257866826152991975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16439926119370640245352241207257866826152991975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144573582612923794420447332750461213878154250810799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH4)) = N3.frac (144573582612923794420447332750461213878154250810799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144573582612923794420447332750461213878154250810799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144573582612923794420447332750461213878154250810799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH4)) = q11EdgeS005G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 3 2 q11EdgeS005G026082P07AtanH4 q11EdgeS005G026082P07AtanH3 q11EdgeS005G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a68436edffec364 : q11EdgeS005G026082P07AtanH2 = N3.frac (1223530618978103318250870849011804372855704626560848103180958728332990940893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanH2_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 2 4 = q11EdgeS005G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH2 = N3.frac (1223530618978103318250870849011804372855704626560848103180958728332990940893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a68436edffec364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH3 = N3.frac (144573582612923794420447332750461213878154250810799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e62459471ee567d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1237289547858337117225 : Int) * (144573582612923794420447332750461213878154250810799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-178879382663404430070863800607631722548342794791166959462873832558912775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH3) = N3.frac (-178879382663404430070863800607631722548342794791166959462873832558912775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-178879382663404430070863800607631722548342794791166959462873832558912775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223530618978103318250870849011804372855704626560848103180958728332990940893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH3)) = N3.frac (1223530618978103318250870849011804372855704626560848103180958728332990940893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223530618978103318250870849011804372855704626560848103180958728332990940893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223530618978103318250870849011804372855704626560848103180958728332990940893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH3)) = q11EdgeS005G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 2 3 q11EdgeS005G026082P07AtanH3 q11EdgeS005G026082P07AtanH2 q11EdgeS005G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16c717733f075fe3 : q11EdgeS005G026082P07AtanH1 = N3.frac (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanH1_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 1 5 = q11EdgeS005G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH1 = N3.frac (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16c717733f075fe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH2 = N3.frac (1223530618978103318250870849011804372855704626560848103180958728332990940893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a68436edffec364
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1237289547858337117225 : Int) * (1223530618978103318250870849011804372855704626560848103180958728332990940893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-302772329269249760377600380542996008805966855831178093515782242188055178760329023907827597436385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH2) = N3.frac (-302772329269249760377600380542996008805966855831178093515782242188055178760329023907827597436385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-302772329269249760377600380542996008805966855831178093515782242188055178760329023907827597436385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH2)) = N3.frac (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH2)) = q11EdgeS005G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 1 4 q11EdgeS005G026082P07AtanH2 q11EdgeS005G026082P07AtanH1 q11EdgeS005G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5848353ce442152 : q11EdgeS005G026082P07AtanH0 = N3.frac (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanH0_exact : hsum (-q11EdgeS005G026082P07AtanDown ^ 2) 0 6 = q11EdgeS005G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge8 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (-1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P07AtanH0 = N3.frac (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5848353ce442152
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P07AtanH1 = N3.frac (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16c717733f075fe3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1237289547858337117225 : Int) * (493110232968460979272872413744623542464418777808555611764250829164744701476567638031396414484912671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-610120137193866366172005649484859620800123611994818011483451205954444713077675525643216708771057909486331212282014857975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH1) = N3.frac (-610120137193866366172005649484859620800123611994818011483451205954444713077675525643216708771057909486331212282014857975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-610120137193866366172005649484859620800123611994818011483451205954444713077675525643216708771057909486331212282014857975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH1)) = N3.frac (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P07AtanDown ^ 2)) * q11EdgeS005G026082P07AtanH1)) = q11EdgeS005G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P07AtanDown ^ 2) 0 5 q11EdgeS005G026082P07AtanH1 q11EdgeS005G026082P07AtanH0 q11EdgeS005G026082P07AtanH1_exact hBridge33
theorem q11EdgeS005G026082P07AtanP0_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae9f24da7a7038d3 : q11EdgeS005G026082P07AtanP1 = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP1_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP1 = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae9f24da7a7038d3
  have hBridge2 : q11EdgeS005G026082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP0 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237289547858337117225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1237289547858337117225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP0 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 0 q11EdgeS005G026082P07AtanP0 q11EdgeS005G026082P07AtanP1 q11EdgeS005G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04c7723385e98037 : q11EdgeS005G026082P07AtanP2 = N3.frac (1530885425239488295625954900956123391700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP2_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP2 = N3.frac (1530885425239488295625954900956123391700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04c7723385e98037
  have hBridge2 : q11EdgeS005G026082P07AtanP1 = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae9f24da7a7038d3
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1237289547858337117225 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1530885425239488295625954900956123391700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP1 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (1530885425239488295625954900956123391700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1530885425239488295625954900956123391700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1530885425239488295625954900956123391700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP1 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 1 q11EdgeS005G026082P07AtanP1 q11EdgeS005G026082P07AtanP2 q11EdgeS005G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07972c9fc7b26430 : q11EdgeS005G026082P07AtanP3 = N3.frac (1894148535617484622508670459748142484767909214110578952730765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP3_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP3 = N3.frac (1894148535617484622508670459748142484767909214110578952730765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07972c9fc7b26430
  have hBridge2 : q11EdgeS005G026082P07AtanP2 = N3.frac (1530885425239488295625954900956123391700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_04c7723385e98037
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1530885425239488295625954900956123391700625 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1894148535617484622508670459748142484767909214110578952730765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP2 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (1894148535617484622508670459748142484767909214110578952730765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1894148535617484622508670459748142484767909214110578952730765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1894148535617484622508670459748142484767909214110578952730765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP2 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 2 q11EdgeS005G026082P07AtanP2 q11EdgeS005G026082P07AtanP3 q11EdgeS005G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_86582551864dd9b3 : q11EdgeS005G026082P07AtanP4 = N3.frac (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP4_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP4 = N3.frac (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86582551864dd9b3
  have hBridge2 : q11EdgeS005G026082P07AtanP3 = N3.frac (1894148535617484622508670459748142484767909214110578952730765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07972c9fc7b26430
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1894148535617484622508670459748142484767909214110578952730765625 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP3 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP3 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 3 q11EdgeS005G026082P07AtanP3 q11EdgeS005G026082P07AtanP4 q11EdgeS005G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53513b160a752002 : q11EdgeS005G026082P07AtanP5 = N3.frac (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP5_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP5 = N3.frac (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53513b160a752002
  have hBridge2 : q11EdgeS005G026082P07AtanP4 = N3.frac (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86582551864dd9b3
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2343610185210688907521085862903920499057676811588239908362173043782106783129625390625 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP4 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP4 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 4 q11EdgeS005G026082P07AtanP4 q11EdgeS005G026082P07AtanP5 q11EdgeS005G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1381ebc622218d5 : q11EdgeS005G026082P07AtanP6 = N3.frac (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanP6_exact : (q11EdgeS005G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P07AtanP6 = N3.frac (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1381ebc622218d5
  have hBridge2 : q11EdgeS005G026082P07AtanP5 = N3.frac (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53513b160a752002
  have hBridge3 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-35175126835 : Int) * (-35175126835 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1237289547858337117225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P07AtanDown ^ 2) = (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanDown) := pow_two q11EdgeS005G026082P07AtanDown
  have hBridge10 : (q11EdgeS005G026082P07AtanDown ^ 2) = N3.frac (1237289547858337117225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2899724386415526988217580266398429359269739557394167350209133913932059850040618689114705218158227041015625 : Int) * (1237289547858337117225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P07AtanP5 * (q11EdgeS005G026082P07AtanDown ^ 2)) = N3.frac (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P07AtanP5 * (q11EdgeS005G026082P07AtanDown ^ 2)) = q11EdgeS005G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P07AtanDown ^ 2) 5 q11EdgeS005G026082P07AtanP5 q11EdgeS005G026082P07AtanP6 q11EdgeS005G026082P07AtanP5_exact hBridge19
def q11EdgeS005G026082P07AtanSeries : QI := ⟨((-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015 : Rat) / (9009 * 2 ^ 520)), ((-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G026082P07AtanShifted : QI := ⟨((9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P07AtanPositive : QI := ⟨((14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G026082P07AtanValue : QI := ⟨((-1054735008639 : Rat) / 1099511627776), ((-1054735008637 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_33c1264f22897239 : q11EdgeS005G026082P07AtanSeries.lo = N3.frac (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99a8b6124c990574 : q11EdgeS005G026082P07AtanSeries.hi = N3.frac (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanSeries_exact : atser q11EdgeS005G026082P07AtanRatio = q11EdgeS005G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P07AtanRatio q11EdgeS005G026082P07AtanDown q11EdgeS005G026082P07AtanUp q11EdgeS005G026082P07AtanH0 q11EdgeS005G026082P07AtanP6 q11EdgeS005G026082P07AtanSeries
    q11EdgeS005G026082P07AtanDown_exact q11EdgeS005G026082P07AtanUp_exact q11EdgeS005G026082P07AtanH0_exact q11EdgeS005G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07AtanDown = N3.frac (-35175126835) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P07AtanUp = N3.frac (-17587563417) (549755813888) := by simp only [q11EdgeS005G026082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P07AtanH0 = N3.frac (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5848353ce442152
  have hBridge7 : q11EdgeS005G026082P07AtanP6 = N3.frac (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1381ebc622218d5
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-35175126835 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-35175126835 : Int) * (1788889045377033786265379980548602369289685990818657076380163482876714357344593272352701013114364459275594566964831998051593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-62924399064879233827965021785266921221746213584368908146042533188223778187661582156493956991130768215435231113024866515931256648798155 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) = N3.frac (-62924399064879233827965021785266921221746213584368908146042533188223778187661582156493956991130768215435231113024866515931256648798155) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082P07AtanDown) = N3.frac (35175126835) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-35175126835) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (35175126835 : Int) * (3587798674981861411600939611294116370367831697279601904052706692039060325182070545644497895183703474210970398474268398681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) = N3.frac (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat)) = N3.frac (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-62924399064879233827965021785266921221746213584368908146042533188223778187661582156493956991130768215435231113024866515931256648798155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) - (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat))) = N3.frac (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-62924399064879233827965021785266921221746213584368908146042533188223778187661582156493956991130768215435231113024866515931256648798155 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (126201273450931916477455191232446141816938315555743321433361458417527231712495675910962870282977305330401035314762881407459055770263671875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-988922099272472733562563417654067739702107161750741019040324121724286127933699880068325799267715137217105976249172245390234338910927832143094318893950802159265 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) + (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat))) = N3.frac (-988922099272472733562563417654067739702107161750741019040324121724286127933699880068325799267715137217105976249172245390234338910927832143094318893950802159265) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-17587563417 : Int) * 1099511627776 - (-35175126835 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082P07AtanUp - q11EdgeS005G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-988922099272472733562563417654067739702107161750741019040324121724286127933699880068325799267715137217105976249172245390234338910927832143094318893950802159265 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) + (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P07AtanUp - q11EdgeS005G026082P07AtanDown)) = N3.frac (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082P07AtanSeries.lo = N3.frac (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33c1264f22897239
  have hBridge53 : q11EdgeS005G026082P07AtanSeries.hi = N3.frac (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a8b6124c990574
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) - (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat))) = q11EdgeS005G026082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082P07AtanDown * q11EdgeS005G026082P07AtanH0) + (((-q11EdgeS005G026082P07AtanDown) * q11EdgeS005G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P07AtanUp - q11EdgeS005G026082P07AtanDown)) = q11EdgeS005G026082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_563f90976b4c21e7 : q11EdgeS005G026082P07AtanShifted.lo = N3.frac (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_964f30cda8f9ace2 : q11EdgeS005G026082P07AtanShifted.hi = N3.frac (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanShifted_exact : atanS q11EdgeS005G026082P07AtanReduced = q11EdgeS005G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P07AtanReduced q11EdgeS005G026082P07AtanRatio q11EdgeS005G026082P07AtanIndex q11EdgeS005G026082P07AtanSeries q11EdgeS005G026082P07AtanShifted
    q11EdgeS005G026082P07AtanIndex_exact q11EdgeS005G026082P07AtanRatio_exact q11EdgeS005G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P07AtanSeries.lo = N3.frac (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33c1264f22897239
  have hBridge9 : q11EdgeS005G026082P07AtanSeries.hi = N3.frac (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a8b6124c990574
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-988922099272472733737478382657059375939860056798911371598600627084546371440338861435018542421234144029700514461378790578170173857189185773832570191536251378015 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082P07AtanSeries.lo) = N3.frac (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-988922099244348900872766643641550930258900526502251898373055396626195982884434906073298530796051299534606977080993364567761586645262741330199610731626433963681 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082P07AtanSeries.hi) = N3.frac (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P07AtanShifted.lo = N3.frac (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_563f90976b4c21e7
  have hBridge21 : q11EdgeS005G026082P07AtanShifted.hi = N3.frac (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964f30cda8f9ace2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082P07AtanSeries.lo) = q11EdgeS005G026082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082P07AtanSeries.hi) = q11EdgeS005G026082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73a7065dac299a96 : q11EdgeS005G026082P07AtanPositive.lo = N3.frac (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68ef4fc52c2f9ee4 : q11EdgeS005G026082P07AtanPositive.hi = N3.frac (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P07AtanPositive_exact : atanP q11EdgeS005G026082P07AtanMagnitude = q11EdgeS005G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P07AtanMagnitude q11EdgeS005G026082P07AtanReduced q11EdgeS005G026082P07AtanShifted q11EdgeS005G026082P07AtanPositive
    q11EdgeS005G026082P07AtanReduced_exact q11EdgeS005G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07AtanMagnitude = N3.frac (1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1040084280465625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1040084280465625000000 < (1483324890633559688317 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082P07AtanShifted.lo = N3.frac (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_563f90976b4c21e7
  have hBridge24 : q11EdgeS005G026082P07AtanShifted.hi = N3.frac (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964f30cda8f9ace2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9016861319323789293840048437954448566196317110225881059664337486237662032298035032269912948010244937401381011097008032833027177279021483916242959441949456919380131596569795051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P07AtanShifted.hi) = N3.frac (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9016861319310378805284314652289143057991811427067902234585022585950107335369762157431264490056411554708147708369430371293327709407074495825412549698232959003927298558984857109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P07AtanShifted.lo) = N3.frac (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082P07AtanPositive.lo = N3.frac (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a7065dac299a96
  have hBridge46 : q11EdgeS005G026082P07AtanPositive.hi = N3.frac (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ef4fc52c2f9ee4
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P07AtanShifted.hi) = q11EdgeS005G026082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P07AtanShifted.lo) = q11EdgeS005G026082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082P07AtanValue_exact : atanI q11EdgeS005G026082P07AtanArgument = q11EdgeS005G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P07AtanArgument q11EdgeS005G026082P07AtanMagnitude q11EdgeS005G026082P07AtanPositive q11EdgeS005G026082P07AtanValue
    q11EdgeS005G026082P07AtanMagnitude_exact q11EdgeS005G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07AtanArgument = N3.frac (-1483324890633559688317) (1040084280465625000000) := by simp only [q11EdgeS005G026082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1040084280465625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1483324890633559688317 : Int) * 1 < (0 : Int) * 1040084280465625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P07AtanPositive.lo = N3.frac (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73a7065dac299a96
  have hBridge10 : q11EdgeS005G026082P07AtanPositive.hi = N3.frac (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ef4fc52c2f9ee4
  have hBridge11 : (-q11EdgeS005G026082P07AtanPositive.hi) = N3.frac (-14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1054735008639 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12898805829900820663647804576908795569619177030101347133861354334963136751873176804509018571873678833048724661256322141159124255895617759889757380549676676822387123960848318464 rfl
  have hInt14 : (-14144511659150118124762378915542596254204993451810823925208559061204514745536076925015286631073000079440887568282832899496332351395920571280996317940936688904601212935792876011 : Int) * 1099511627776 < ((-1054735008639 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1846182163367350389826608412451124811540687066299638210366131632625897934031679727962671559008356442837444407396272198701894876215322993118960971976667515177612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P07AtanPositive.hi)) = N3.frac (-1054735008639) 1099511627776 := root129_rdn_cert (-1054735008639 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P07AtanPositive.lo) = N3.frac (-14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1054735008637 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12898806018880352335231458467304124806417540191912062789258197556823171703437889161227833752525414181913956381701555134818332214244073901543712930705543188656981350771029180415 rfl
  have hInt19 : (-14144511659136707636132920189910949890733115703706045498223444840434955121886666620338692999689642414085295814900845061577202038180710611490860812536665487224104788135576217109 : Int) * 1099511627776 ≤ (-1054735008637 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1846181974387818718242954522055795574742323904488922554969288410765862982466967371243856378356621093972212686951039205042686917866866851465005421820801003343018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P07AtanPositive.lo)) = N3.frac (-1054735008637) 1099511627776 := root129_rup_cert (-1054735008637 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P07AtanValue.lo = N3.frac (-1054735008639) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P07AtanValue.hi = N3.frac (-1054735008637) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1054735008639 : Int) * 1099511627776 = (-1054735008639 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P07AtanPositive.hi)) = q11EdgeS005G026082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1054735008637 : Int) * 1099511627776 = (-1054735008637 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P07AtanPositive.lo)) = q11EdgeS005G026082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P07 : EV := ⟨⟨((135639836727 : Rat) / 1099511627776), ((67819918375 : Rat) / 549755813888)⟩, ⟨((224934949121 : Rat) / 1099511627776), ((449869898283 : Rat) / 2199023255552)⟩, ⟨((-1054735008639 : Rat) / 1099511627776), ((-1054735008637 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082P07AtU_exact : edge q11EdgeS005G026082P07U q11EdgeS005G026082Y = q11EdgeS005G026082P07 := by
  refine q11Edge082_exact q11EdgeS005G026082P07U q11EdgeS005G026082Y q11EdgeS005G026082P07LogArgument q11EdgeS005G026082P07AtanArgument q11EdgeS005G026082P07LogValue q11EdgeS005G026082P07AtanValue q11EdgeS005G026082P07
    q11EdgeS005G026082P07LogArgument_exact q11EdgeS005G026082P07AtanArgument_exact q11EdgeS005G026082P07LogValue_exact q11EdgeS005G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P07U = N3.frac (-1483324890633559688317) (1476469291588425100625) := by simp only [q11EdgeS005G026082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1476469291588425100625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1483324890633559688317 : Int) * 1 < (0 : Int) * 1476469291588425100625 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P07LogValue.lo = N3.frac (224934949121) (549755813888) := by simp only [q11EdgeS005G026082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P07LogValue.hi = N3.frac (449869898283) (1099511627776) := by simp only [q11EdgeS005G026082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (224934949121 : Int) * (1099511627776 : Int) = (224934949121 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) = N3.frac (224934949121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (449869898283 : Int) * (2199023255552 : Int) = (449869898283 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) = N3.frac (449869898283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P07AtanValue.lo = N3.frac (-1054735008639) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P07AtanValue.hi = N3.frac (-1054735008637) (1099511627776) := by simp only [q11EdgeS005G026082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((449869898283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1749153357269 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1749153357269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1483324890633559688317 : Int) * (-1749153357269 : Int) * (3246790308311333734056900689920000 : Int) = (2594562712372363181259981786326273 : Int) * 1476469291588425100625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (2594562712372363181259981786326273) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-1054735008639 : Int) * (40584878853891671675711258624 : Int) = (-27425332563554977082938359375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.lo) = N3.frac (-27425332563554977082938359375) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3246790308311333734056900689920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2594562712372363181259981786326273 : Int) * 40584878853891671675711258624 + (-27425332563554977082938359375 : Int) * 3246790308311333734056900689920000) * (3246790308311333734056900689920000 : Int) = (400536107287965014624913036326273 : Int) * 3246790308311333734056900689920000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.lo)) = N3.frac (400536107287965014624913036326273) (3246790308311333734056900689920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((224934949121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-874576678655 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-874576678655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1476469291588425100625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (324679030831133373405690068992000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1483324890633559688317 : Int) * (-874576678655 : Int) * (324679030831133373405690068992000 : Int) = (259456271243317950177595773354727 : Int) * 1476469291588425100625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (259456271243317950177595773354727) (324679030831133373405690068992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-1054735008637 : Int) * (40584878853891671675711258624 : Int) = (-27425332563502972868915078125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.hi) = N3.frac (-27425332563502972868915078125) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (324679030831133373405690068992000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (324679030831133373405690068992000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((259456271243317950177595773354727 : Int) * 40584878853891671675711258624 + (-27425332563502972868915078125 : Int) * 324679030831133373405690068992000) * (324679030831133373405690068992000 : Int) = (40053610735294167226275148354727 : Int) * 324679030831133373405690068992000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.hi)) = N3.frac (40053610735294167226275148354727) (324679030831133373405690068992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3246790308311333734056900689920000 : Nat) := by decide +kernel
  have hInt79 : (135639836727 : Int) * 3246790308311333734056900689920000 ≤ (400536107287965014624913036326273 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (400536107287965014624913036326273 : Int) * 1099511627776 < ((135639836727 : Int)+1) * 3246790308311333734056900689920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.lo))) = N3.frac (135639836727) 1099511627776 := root129_rdn_cert (135639836727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (324679030831133373405690068992000 : Nat) := by decide +kernel
  have hInt83 : ((135639836750 : Int)-1) * 324679030831133373405690068992000 < (40053610735294167226275148354727 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (40053610735294167226275148354727 : Int) * 1099511627776 ≤ (135639836750 : Int) * 324679030831133373405690068992000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.hi))) = N3.frac (135639836750) 1099511627776 := root129_rup_cert (135639836750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P07.g.lo = N3.frac (135639836727) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (135639836727 : Int) * 1099511627776 = (135639836727 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.lo))) = q11EdgeS005G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P07.g.hi = N3.frac (67819918375) (549755813888) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (135639836750 : Int) * 549755813888 = (67819918375 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P07AtanValue.hi))) = q11EdgeS005G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P07.l.lo = N3.frac (224934949121) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (224934949121 : Int) * 1099511627776 = (224934949121 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.lo) = q11EdgeS005G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P07.l.hi = N3.frac (449869898283) (2199023255552) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (449869898283 : Int) * 2199023255552 = (449869898283 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P07LogValue.hi) = q11EdgeS005G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P07.a.lo = N3.frac (-1054735008639) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1054735008639 : Int) * 1099511627776 = (-1054735008639 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P07AtanValue.lo = q11EdgeS005G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P07.a.hi = N3.frac (-1054735008637) (1099511627776) := by simp only [q11EdgeS005G026082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1054735008637 : Int) * 1099511627776 = (-1054735008637 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P07AtanValue.hi = q11EdgeS005G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P07_exact : edge (q11EdgeS005G026082X - pinnedEdge 7) q11EdgeS005G026082Y = q11EdgeS005G026082P07 := by
  rw [q11EdgeS005G026082P07U_exact]
  exact q11EdgeS005G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
