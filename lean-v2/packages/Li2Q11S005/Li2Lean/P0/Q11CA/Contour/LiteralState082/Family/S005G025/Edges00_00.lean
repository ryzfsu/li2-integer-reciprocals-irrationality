/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082P00U : Rat := ((-3700302384310222478169 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082P00LogArgument : Rat := ((962550832607411348913497015295753315681592561 : Rat) / 1696423511711205025198814693701083714025000000)
def q11EdgeS005G025082P00AtanArgument : Rat := ((-3700302384310222478169 : Rat) / 30803548413650000000000)
theorem q11EdgeS005G025082P00U_exact : q11EdgeS005G025082X - pinnedEdge 0 = q11EdgeS005G025082P00U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (8 : Int) * 41187662129710700845000) * (41187662129710700845000 : Int) = (-3700302384310222478169 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 0) = N3.frac (-3700302384310222478169) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P00U = N3.frac (-3700302384310222478169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3700302384310222478169 : Int) * 41187662129710700845000 = (-3700302384310222478169 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 0) = q11EdgeS005G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P00LogArgument_exact : q11EdgeS005G025082P00U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P00LogArgument := by
  have hBridge1 : q11EdgeS005G025082P00U = N3.frac (-3700302384310222478169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3700302384310222478169 : Int) * (-3700302384310222478169 : Int) * (1696423511711205025198814693701083714025000000 : Int) = (13692237735331917407174515295753315681592561 : Int) * 41187662129710700845000 * 41187662129710700845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00U * q11EdgeS005G025082P00U) = N3.frac (13692237735331917407174515295753315681592561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00U ^ 2) = (q11EdgeS005G025082P00U * q11EdgeS005G025082P00U) := pow_two q11EdgeS005G025082P00U
  have hBridge8 : (q11EdgeS005G025082P00U ^ 2) = N3.frac (13692237735331917407174515295753315681592561) (1696423511711205025198814693701083714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((13692237735331917407174515295753315681592561 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 1696423511711205025198814693701083714025000000) * (1696423511711205025198814693701083714025000000 : Int) = (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P00U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P00LogArgument = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 = (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P00U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P00AtanArgument_exact : q11EdgeS005G025082P00U / q11EdgeS005G025082Y = q11EdgeS005G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P00U = N3.frac (-3700302384310222478169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3700302384310222478169 : Int) * 8237532425942140169 * (30803548413650000000000 : Int) = (-3700302384310222478169 : Int) * 41187662129710700845000 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00U / q11EdgeS005G025082Y) = N3.frac (-3700302384310222478169) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P00AtanArgument = N3.frac (-3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3700302384310222478169 : Int) * 30803548413650000000000 = (-3700302384310222478169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P00U / q11EdgeS005G025082Y) = q11EdgeS005G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P00LogK : Int := -1
def q11EdgeS005G025082P00LogDown : Rat := ((311931491597 : Rat) / 274877906944)
def q11EdgeS005G025082P00LogUp : Rat := ((1247725966389 : Rat) / 1099511627776)
def q11EdgeS005G025082P00LogY : Rat := ((37053584653 : Rat) / 586809398541)
theorem q11EdgeS005G025082P00LogK_exact : logRed q11EdgeS005G025082P00LogArgument = q11EdgeS005G025082P00LogK := by
  have hBridge1 : q11EdgeS005G025082P00LogArgument = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1696423511711205025198814693701083714025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-80849640595651109661094928768535906182094959 : Int) * 962550832607411348913497015295753315681592561 + (45874092367921712575749320732277883560671538 : Int) * 1696423511711205025198814693701083714025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P00LogArgument.num = (962550832607411348913497015295753315681592561 : Int) ∧ q11EdgeS005G025082P00LogArgument.den = (1696423511711205025198814693701083714025000000 : Nat) := N3.canonical hInt2 (-80849640595651109661094928768535906182094959) (45874092367921712575749320732277883560671538) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 962550832607411348913497015295753315681592561 := by decide +kernel
  have hInt6 : (962550832607411348913497015295753315681592561 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 962550832607411348913497015295753315681592561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 150 ≤ 1696423511711205025198814693701083714025000000 := by decide +kernel
  have hInt9 : (1696423511711205025198814693701083714025000000 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1696423511711205025198814693701083714025000000 = 150 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (962550832607411348913497015295753315681592561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P00LogArgument / pow2z (-1 : Int)) = N3.frac (962550832607411348913497015295753315681592561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (848211755855602512599407346850541857012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (962550832607411348913497015295753315681592561 : Int) * 3 ≤ (4 : Int) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (848211755855602512599407346850541857012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 848211755855602512599407346850541857012500000 ≤ (962550832607411348913497015295753315681592561 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (149 : Int) - 150 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 962550832607411348913497015295753315681592561 : Int) - (Nat.log2 1696423511711205025198814693701083714025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G025082P00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G025082P00LogDown_exact : rdn (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK) = q11EdgeS005G025082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G025082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G025082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G025082P00LogArgument = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (962550832607411348913497015295753315681592561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK) = N3.frac (962550832607411348913497015295753315681592561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (848211755855602512599407346850541857012500000 : Nat) := by decide +kernel
  have hInt18 : (1247725966388 : Int) * 848211755855602512599407346850541857012500000 ≤ (962550832607411348913497015295753315681592561 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (962550832607411348913497015295753315681592561 : Int) * 1099511627776 < ((1247725966388 : Int)+1) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK)) = N3.frac (1247725966388) 1099511627776 := root129_rdn_cert (1247725966388 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P00LogDown = N3.frac (311931491597) (274877906944) := by simp only [q11EdgeS005G025082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1247725966388 : Int) * 274877906944 = (311931491597 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK)) = q11EdgeS005G025082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G025082P00LogUp_exact : rup (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK) = q11EdgeS005G025082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G025082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G025082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G025082P00LogArgument = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1696423511711205025198814693701083714025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (848211755855602512599407346850541857012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (962550832607411348913497015295753315681592561 : Int) * 2 * (848211755855602512599407346850541857012500000 : Int) = (962550832607411348913497015295753315681592561 : Int) * 1696423511711205025198814693701083714025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK) = N3.frac (962550832607411348913497015295753315681592561) (848211755855602512599407346850541857012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (848211755855602512599407346850541857012500000 : Nat) := by decide +kernel
  have hInt25 : ((1247725966389 : Int)-1) * 848211755855602512599407346850541857012500000 < (962550832607411348913497015295753315681592561 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (962550832607411348913497015295753315681592561 : Int) * 1099511627776 ≤ (1247725966389 : Int) * 848211755855602512599407346850541857012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK)) = N3.frac (1247725966389) 1099511627776 := root129_rup_cert (1247725966389 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G025082P00LogUp = N3.frac (1247725966389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1247725966389 : Int) * 1099511627776 = (1247725966389 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G025082P00LogArgument / pow2z q11EdgeS005G025082P00LogK)) = q11EdgeS005G025082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G025082P00LogY_exact : logCoordinate q11EdgeS005G025082P00LogDown = q11EdgeS005G025082P00LogY := by
  have hBridge1 : q11EdgeS005G025082P00LogDown = N3.frac (311931491597) (274877906944) := by simp only [q11EdgeS005G025082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((311931491597 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (37053584653 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P00LogDown - (1 : Rat)) = N3.frac (37053584653) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((311931491597 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (586809398541 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P00LogDown + (1 : Rat)) = N3.frac (586809398541) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37053584653 : Int) * 274877906944 * (586809398541 : Int) = (37053584653 : Int) * 274877906944 * (586809398541 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P00LogDown - (1 : Rat)) / (q11EdgeS005G025082P00LogDown + (1 : Rat))) = N3.frac (37053584653) (586809398541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P00LogDown = ((q11EdgeS005G025082P00LogDown - (1 : Rat)) / (q11EdgeS005G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P00LogDown = N3.frac (37053584653) (586809398541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37053584653 : Int) * 586809398541 = (37053584653 : Int) * 586809398541 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P00LogDown = q11EdgeS005G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P00LogH0 : Rat := ((622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844 : Rat) / 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795)
def q11EdgeS005G025082P00LogH1 : Rat := ((602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961 : Rat) / 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195)
def q11EdgeS005G025082P00LogH2 : Rat := ((1050971119536913356184758662551269880534947700800606381648905187460154144 : Rat) / 5239886030393184174486599007893184119713311605541548927558126523520472595)
def q11EdgeS005G025082P00LogH3 : Rat := ((436122788368630163350039025335356042738222381325 : Rat) / 3043390738084224997905958999406492753670284927199)
def q11EdgeS005G025082P00LogH4 : Rat := ((140746469836936490236636 : Rat) / 1262599324125517300738497)
def q11EdgeS005G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P00LogP1 : Rat := ((1372968135637037130409 : Rat) / 344345270216050172928681)
def q11EdgeS005G025082P00LogP2 : Rat := ((1885041501474641587132609339949733272507281 : Rat) / 118573665120164610308024376600252964428712399761)
def q11EdgeS005G025082P00LogP3 : Rat := ((2588101915878079838480177061703097077371778016713922100799007929 : Rat) / 40830280756310526034960511749817019114649181341882199435517869014445241)
def q11EdgeS005G025082P00LogP4 : Rat := ((3553381462281771180916237028686691329260647057758584570678882101101907272164198012961 : Rat) / 14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121)
def q11EdgeS005G025082P00LogP5 : Rat := ((4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049 : Rat) / 4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401)
def q11EdgeS005G025082P00LogP6 : Rat := ((6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041 : Rat) / 1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081)
theorem q11EdgeS005G025082P00LogH6_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 6 0 = q11EdgeS005G025082P00LogH6 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P00LogH5_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 5 1 = q11EdgeS005G025082P00LogH5 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 344345270216050172928681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH6)) = q11EdgeS005G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 5 0 q11EdgeS005G025082P00LogH6 q11EdgeS005G025082P00LogH5 q11EdgeS005G025082P00LogH6_exact hBridge32
theorem q11EdgeS005G025082P00LogH4_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 4 2 = q11EdgeS005G025082P00LogH4 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH4 = N3.frac (140746469836936490236636) (1262599324125517300738497) := by simp only [q11EdgeS005G025082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3787797972376551902215491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (1 : Int) * (3787797972376551902215491 : Int) = (1372968135637037130409 : Int) * 344345270216050172928681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH5) = N3.frac (1372968135637037130409) (3787797972376551902215491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3787797972376551902215491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1262599324125517300738497 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3787797972376551902215491 + (1372968135637037130409 : Int) * 9) * (1262599324125517300738497 : Int) = (140746469836936490236636 : Int) * 9 * 3787797972376551902215491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH5)) = N3.frac (140746469836936490236636) (1262599324125517300738497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1262599324125517300738497 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1262599324125517300738497 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140746469836936490236636 : Int) * 1262599324125517300738497 = (140746469836936490236636 : Int) * 1262599324125517300738497 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH5)) = q11EdgeS005G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 4 1 q11EdgeS005G025082P00LogH5 q11EdgeS005G025082P00LogH4 q11EdgeS005G025082P00LogH5_exact hBridge32
theorem q11EdgeS005G025082P00LogH3_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 3 3 = q11EdgeS005G025082P00LogH3 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH3 = N3.frac (436122788368630163350039025335356042738222381325) (3043390738084224997905958999406492753670284927199) := by simp only [q11EdgeS005G025082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH4 = N3.frac (140746469836936490236636) (1262599324125517300738497) := by simp only [q11EdgeS005G025082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1262599324125517300738497 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (434770105440603571129422714200927536238612132457 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (140746469836936490236636 : Int) * (434770105440603571129422714200927536238612132457 : Int) = (193240418289513174373758733489786642801464124 : Int) * 344345270216050172928681 * 1262599324125517300738497 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH4) = N3.frac (193240418289513174373758733489786642801464124) (434770105440603571129422714200927536238612132457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (434770105440603571129422714200927536238612132457 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3043390738084224997905958999406492753670284927199 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 434770105440603571129422714200927536238612132457 + (193240418289513174373758733489786642801464124 : Int) * 7) * (3043390738084224997905958999406492753670284927199 : Int) = (436122788368630163350039025335356042738222381325 : Int) * 7 * 434770105440603571129422714200927536238612132457 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH4)) = N3.frac (436122788368630163350039025335356042738222381325) (3043390738084224997905958999406492753670284927199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3043390738084224997905958999406492753670284927199 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3043390738084224997905958999406492753670284927199 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (436122788368630163350039025335356042738222381325 : Int) * 3043390738084224997905958999406492753670284927199 = (436122788368630163350039025335356042738222381325 : Int) * 3043390738084224997905958999406492753670284927199 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH4)) = q11EdgeS005G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 3 2 q11EdgeS005G025082P00LogH4 q11EdgeS005G025082P00LogH3 q11EdgeS005G025082P00LogH4_exact hBridge32
theorem q11EdgeS005G025082P00LogH2_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 2 4 = q11EdgeS005G025082P00LogH2 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH2 = N3.frac (1050971119536913356184758662551269880534947700800606381648905187460154144) (5239886030393184174486599007893184119713311605541548927558126523520472595) := by simp only [q11EdgeS005G025082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH3 = N3.frac (436122788368630163350039025335356042738222381325) (3043390738084224997905958999406492753670284927199) := by simp only [q11EdgeS005G025082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3043390738084224997905958999406492753670284927199 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1047977206078636834897319801578636823942662321108309785511625304704094519 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (436122788368630163350039025335356042738222381325 : Int) * (1047977206078636834897319801578636823942662321108309785511625304704094519 : Int) = (598782691655304257487772194526611318457075938459319227455976551211925 : Int) * 344345270216050172928681 * 3043390738084224997905958999406492753670284927199 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH3) = N3.frac (598782691655304257487772194526611318457075938459319227455976551211925) (1047977206078636834897319801578636823942662321108309785511625304704094519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1047977206078636834897319801578636823942662321108309785511625304704094519 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5239886030393184174486599007893184119713311605541548927558126523520472595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1047977206078636834897319801578636823942662321108309785511625304704094519 + (598782691655304257487772194526611318457075938459319227455976551211925 : Int) * 5) * (5239886030393184174486599007893184119713311605541548927558126523520472595 : Int) = (1050971119536913356184758662551269880534947700800606381648905187460154144 : Int) * 5 * 1047977206078636834897319801578636823942662321108309785511625304704094519 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH3)) = N3.frac (1050971119536913356184758662551269880534947700800606381648905187460154144) (5239886030393184174486599007893184119713311605541548927558126523520472595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5239886030393184174486599007893184119713311605541548927558126523520472595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5239886030393184174486599007893184119713311605541548927558126523520472595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1050971119536913356184758662551269880534947700800606381648905187460154144 : Int) * 5239886030393184174486599007893184119713311605541548927558126523520472595 = (1050971119536913356184758662551269880534947700800606381648905187460154144 : Int) * 5239886030393184174486599007893184119713311605541548927558126523520472595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH3)) = q11EdgeS005G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 2 3 q11EdgeS005G025082P00LogH3 q11EdgeS005G025082P00LogH2 q11EdgeS005G025082P00LogH3_exact hBridge32
theorem q11EdgeS005G025082P00LogH1_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 1 5 = q11EdgeS005G025082P00LogH1 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH1 = N3.frac (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961) (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195) := by simp only [q11EdgeS005G025082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH2 = N3.frac (1050971119536913356184758662551269880534947700800606381648905187460154144) (5239886030393184174486599007893184119713311605541548927558126523520472595) := by simp only [q11EdgeS005G025082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5239886030393184174486599007893184119713311605541548927558126523520472595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (1050971119536913356184758662551269880534947700800606381648905187460154144 : Int) * (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) = (1442949858598965620430108217721315320573605682625641879838506181271744460256332246922569764896 : Int) * 344345270216050172928681 * 5239886030393184174486599007893184119713311605541548927558126523520472595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH2) = N3.frac (1442949858598965620430108217721315320573605682625641879838506181271744460256332246922569764896) (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 + (1442949858598965620430108217721315320573605682625641879838506181271744460256332246922569764896 : Int) * 3) * (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) = (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961 : Int) * 3 * 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH2)) = N3.frac (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961) (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961 : Int) * 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 = (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961 : Int) * 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH2)) = q11EdgeS005G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 1 4 q11EdgeS005G025082P00LogH2 q11EdgeS005G025082P00LogH1 q11EdgeS005G025082P00LogH2_exact hBridge32
theorem q11EdgeS005G025082P00LogH0_exact : hsum (q11EdgeS005G025082P00LogY ^ 2) 0 6 = q11EdgeS005G025082P00LogH0 := by
  have hBridge1 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge8 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P00LogH0 = N3.frac (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844) (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795) := by simp only [q11EdgeS005G025082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P00LogH1 = N3.frac (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961) (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195) := by simp only [q11EdgeS005G025082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1372968135637037130409 : Int) * (602886273537614796859210879508318320840284821464398257288018257023637898210537764800440019763961 : Int) * (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) = (827743642980099781649572181923854686612589648148199268477899739170394397094181968243069794927885953113691960955390049 : Int) * 344345270216050172928681 * 1804329971037047493716342313871791016559133647345317846224539252527098461250844297660552349997195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH1) = N3.frac (827743642980099781649572181923854686612589648148199268477899739170394397094181968243069794927885953113691960955390049) (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 + (827743642980099781649572181923854686612589648148199268477899739170394397094181968243069794927885953113691960955390049 : Int) * 1) * (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) = (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844 : Int) * 1 * 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH1)) = N3.frac (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844) (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844 : Int) * 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 = (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844 : Int) * 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P00LogY ^ 2) * q11EdgeS005G025082P00LogH1)) = q11EdgeS005G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 0 5 q11EdgeS005G025082P00LogH1 q11EdgeS005G025082P00LogH0 q11EdgeS005G025082P00LogH1_exact hBridge32
theorem q11EdgeS005G025082P00LogP0_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P00LogP0 := by
  have hBridge1 : q11EdgeS005G025082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P00LogP1_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P00LogP1 := by
  have hBridge1 : q11EdgeS005G025082P00LogP1 = N3.frac (1372968135637037130409) (344345270216050172928681) := by simp only [q11EdgeS005G025082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1372968135637037130409 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 1 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP0 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1372968135637037130409 : Int) * 344345270216050172928681 = (1372968135637037130409 : Int) * 344345270216050172928681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP0 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 0 q11EdgeS005G025082P00LogP0 q11EdgeS005G025082P00LogP1 q11EdgeS005G025082P00LogP0_exact hBridge19
theorem q11EdgeS005G025082P00LogP2_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P00LogP2 := by
  have hBridge1 : q11EdgeS005G025082P00LogP2 = N3.frac (1885041501474641587132609339949733272507281) (118573665120164610308024376600252964428712399761) := by simp only [q11EdgeS005G025082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP1 = N3.frac (1372968135637037130409) (344345270216050172928681) := by simp only [q11EdgeS005G025082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (118573665120164610308024376600252964428712399761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1372968135637037130409 : Int) * (1372968135637037130409 : Int) * (118573665120164610308024376600252964428712399761 : Int) = (1885041501474641587132609339949733272507281 : Int) * 344345270216050172928681 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP1 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (1885041501474641587132609339949733272507281) (118573665120164610308024376600252964428712399761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118573665120164610308024376600252964428712399761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (118573665120164610308024376600252964428712399761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1885041501474641587132609339949733272507281 : Int) * 118573665120164610308024376600252964428712399761 = (1885041501474641587132609339949733272507281 : Int) * 118573665120164610308024376600252964428712399761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP1 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 1 q11EdgeS005G025082P00LogP1 q11EdgeS005G025082P00LogP2 q11EdgeS005G025082P00LogP1_exact hBridge19
theorem q11EdgeS005G025082P00LogP3_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P00LogP3 := by
  have hBridge1 : q11EdgeS005G025082P00LogP3 = N3.frac (2588101915878079838480177061703097077371778016713922100799007929) (40830280756310526034960511749817019114649181341882199435517869014445241) := by simp only [q11EdgeS005G025082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP2 = N3.frac (1885041501474641587132609339949733272507281) (118573665120164610308024376600252964428712399761) := by simp only [q11EdgeS005G025082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (118573665120164610308024376600252964428712399761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40830280756310526034960511749817019114649181341882199435517869014445241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1885041501474641587132609339949733272507281 : Int) * (1372968135637037130409 : Int) * (40830280756310526034960511749817019114649181341882199435517869014445241 : Int) = (2588101915878079838480177061703097077371778016713922100799007929 : Int) * 118573665120164610308024376600252964428712399761 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP2 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (2588101915878079838480177061703097077371778016713922100799007929) (40830280756310526034960511749817019114649181341882199435517869014445241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40830280756310526034960511749817019114649181341882199435517869014445241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40830280756310526034960511749817019114649181341882199435517869014445241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2588101915878079838480177061703097077371778016713922100799007929 : Int) * 40830280756310526034960511749817019114649181341882199435517869014445241 = (2588101915878079838480177061703097077371778016713922100799007929 : Int) * 40830280756310526034960511749817019114649181341882199435517869014445241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP2 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 2 q11EdgeS005G025082P00LogP2 q11EdgeS005G025082P00LogP3 q11EdgeS005G025082P00LogP2_exact hBridge19
theorem q11EdgeS005G025082P00LogP4_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P00LogP4 := by
  have hBridge1 : q11EdgeS005G025082P00LogP4 = N3.frac (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961) (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121) := by simp only [q11EdgeS005G025082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP3 = N3.frac (2588101915878079838480177061703097077371778016713922100799007929) (40830280756310526034960511749817019114649181341882199435517869014445241) := by simp only [q11EdgeS005G025082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (40830280756310526034960511749817019114649181341882199435517869014445241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2588101915878079838480177061703097077371778016713922100799007929 : Int) * (1372968135637037130409 : Int) * (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 : Int) = (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961 : Int) * 40830280756310526034960511749817019114649181341882199435517869014445241 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP3 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961) (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961 : Int) * 14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 = (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961 : Int) * 14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP3 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 3 q11EdgeS005G025082P00LogP3 q11EdgeS005G025082P00LogP4 q11EdgeS005G025082P00LogP3_exact hBridge19
theorem q11EdgeS005G025082P00LogP5_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P00LogP5 := by
  have hBridge1 : q11EdgeS005G025082P00LogP5 = N3.frac (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049) (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401) := by simp only [q11EdgeS005G025082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP4 = N3.frac (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961) (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121) := by simp only [q11EdgeS005G025082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3553381462281771180916237028686691329260647057758584570678882101101907272164198012961 : Int) * (1372968135637037130409 : Int) * (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 : Int) = (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049 : Int) * 14059714060028941509477992056143826103058184265028450749801604565146221775980604916835472857121 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP4 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049) (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049 : Int) * 4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 = (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049 : Int) * 4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP4 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 4 q11EdgeS005G025082P00LogP4 q11EdgeS005G025082P00LogP5 q11EdgeS005G025082P00LogP4_exact hBridge19
theorem q11EdgeS005G025082P00LogP6_exact : (q11EdgeS005G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P00LogP6 := by
  have hBridge1 : q11EdgeS005G025082P00LogP6 = N3.frac (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041) (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081) := by simp only [q11EdgeS005G025082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P00LogP5 = N3.frac (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049) (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401) := by simp only [q11EdgeS005G025082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge10 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge9.trans hBridge8
  have hInt11 : (4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4878679521476212152739829326974742913804699978104985515529838036625585367108207985162059662978535229231049 : Int) * (1372968135637037130409 : Int) * (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 : Int) = (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041 : Int) * 4841396037161065725892467184713098202198656713446488436803403961237560629882251263866351992648795928924007243235987401 * 344345270216050172928681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P00LogP5 * (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041) (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041 : Int) * 1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 = (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041 : Int) * 1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P00LogP5 * (q11EdgeS005G025082P00LogY ^ 2)) = q11EdgeS005G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00LogY ^ 2) 5 q11EdgeS005G025082P00LogP5 q11EdgeS005G025082P00LogP6 q11EdgeS005G025082P00LogP5_exact hBridge19
def q11EdgeS005G025082P00LogPositive : QI := ⟨((-623082925391 : Rat) / 1099511627776), ((-623082925389 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P00LogPositive_exact : logPos q11EdgeS005G025082P00LogArgument q11EdgeS005G025082P00LogK = q11EdgeS005G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P00LogArgument q11EdgeS005G025082P00LogK q11EdgeS005G025082P00LogDown q11EdgeS005G025082P00LogUp q11EdgeS005G025082P00LogY q11EdgeS005G025082P00LogH0 q11EdgeS005G025082P00LogP6 q11EdgeS005G025082P00LogPositive
    q11EdgeS005G025082P00LogDown_exact q11EdgeS005G025082P00LogUp_exact q11EdgeS005G025082P00LogY_exact q11EdgeS005G025082P00LogH0_exact q11EdgeS005G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00LogDown = N3.frac (311931491597) (274877906944) := by simp only [q11EdgeS005G025082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P00LogUp = N3.frac (1247725966389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P00LogY = N3.frac (37053584653) (586809398541) := by simp only [q11EdgeS005G025082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P00LogH0 = N3.frac (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844) (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795) := by simp only [q11EdgeS005G025082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P00LogP6 = N3.frac (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041) (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081) := by simp only [q11EdgeS005G025082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (311931491597 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (586809398541 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 586809398541 ≤ (37053584653 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G025082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37053584653 : Int) * (622140235078650201271182860886771457302106867873780881991581408097990675231983094164424908851523363498361288176240439844 : Int) * (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) = (23052525866524085345777262345310708841007791824013826030048064938299837203912915992686388661191729957393820218216453121041608114132 : Int) * 586809398541 * 621312491435670101489533288704847602615494278225632682723103508358820280834888912196181839056595477545247596215285049795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0) = N3.frac (23052525866524085345777262345310708841007791824013826030048064938299837203912915992686388661191729957393820218216453121041608114132) (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (23052525866524085345777262345310708841007791824013826030048064938299837203912915992686388661191729957393820218216453121041608114132 : Int) * (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) = (46105051733048170691554524690621417682015583648027652060096129876599674407825831985372777322383459914787640436432906242083216228264 : Int) * 1 * 364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) = N3.frac (46105051733048170691554524690621417682015583648027652060096129876599674407825831985372777322383459914787640436432906242083216228264) (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (978276888290702580076875490872390583217712022312456632528886800004854094332289105066918471125243220474169443885309706159975845866966038926504843928749821 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37053584653 : Int) * (6698271526971787448757898088611091252087316686203996103768200368547529162830348204392534357696346197233046565815075470604869041 : Int) * (978276888290702580076875490872390583217712022312456632528886800004854094332289105066918471125243220474169443885309706159975845866966038926504843928749821 : Int) = (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 586809398541 * 1667111826639141661915066758655319741121773994433499003948065328819002233228052180736447989448909368323220814576059747213400155231522987548081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) = N3.frac (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773) (978276888290702580076875490872390583217712022312456632528886800004854094332289105066918471125243220474169443885309706159975845866966038926504843928749821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (586809398541 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (37053584653 : Int) * (37053584653 : Int) * (344345270216050172928681 : Int) = (1372968135637037130409 : Int) * 586809398541 * 586809398541 := by decide +kernel
  have hBridge36 : (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) = N3.frac (1372968135637037130409) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G025082P00LogY ^ 2) = (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogY) := pow_two q11EdgeS005G025082P00LogY
  have hBridge38 : (q11EdgeS005G025082P00LogY ^ 2) = N3.frac (1372968135637037130409) (344345270216050172928681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 344345270216050172928681 - (1372968135637037130409 : Int) * 1) * (344345270216050172928681 : Int) = (342972302080413135798272 : Int) * 1 * 344345270216050172928681 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2)) = N3.frac (342972302080413135798272) (344345270216050172928681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (978276888290702580076875490872390583217712022312456632528886800004854094332289105066918471125243220474169443885309706159975845866966038926504843928749821 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (344345270216050172928681 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (974376317812093801642236164100809418049006451676442838736625776614070211738370601497613580064686136204426053200278719935218105208255669597856614372605952 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (342972302080413135798272 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 344345270216050172928681 * (974376317812093801642236164100809418049006451676442838736625776614070211738370601497613580064686136204426053200278719935218105208255669597856614372605952 : Int) = (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 978276888290702580076875490872390583217712022312456632528886800004854094332289105066918471125243220474169443885309706159975845866966038926504843928749821 * (342972302080413135798272 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))) = N3.frac (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773) (974376317812093801642236164100809418049006451676442838736625776614070211738370601497613580064686136204426053200278719935218105208255669597856614372605952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (974376317812093801642236164100809418049006451676442838736625776614070211738370601497613580064686136204426053200278719935218105208255669597856614372605952 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * (487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 : Int) = (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 1 * 974376317812093801642236164100809418049006451676442838736625776614070211738370601497613580064686136204426053200278719935218105208255669597856614372605952 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2)))) = N3.frac (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773) (487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G025082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G025082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G025082P00LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G025082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1247725966389 : Int) * 274877906944 - (311931491597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1247725966388 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (311931491597 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1247725966388 : Int) = (1 : Int) * 1099511627776 * (311931491597 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) / q11EdgeS005G025082P00LogDown) = N3.frac (1) (1247725966388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((46105051733048170691554524690621417682015583648027652060096129876599674407825831985372777322383459914787640436432906242083216228264 : Int) * 487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 - (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095) * (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) = (2156284872330001181126105719998960242830518161674589470241068985653428293293643749412539806763641463860683246636385947742862037705407471172493413638949737 : Int) * 364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 * 487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) = N3.frac (2156284872330001181126105719998960242830518161674589470241068985653428293293643749412539806763641463860683246636385947742862037705407471172493413638949737) (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G025082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2156284872330001181126105719998960242830518161674589470241068985653428293293643749412539806763641463860683246636385947742862037705407471172493413638949737 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) * (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Int) = (-921532972702702948676151240845890476190701073440405992249033259218189494292689445825895643326398224036102109515634412690380299042206714174611984803349323823779759442663 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogK : Rat) * L2.hi)) = N3.frac (-921532972702702948676151240845890476190701073440405992249033259218189494292689445825895643326398224036102109515634412690380299042206714174611984803349323823779759442663) (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((46105051733048170691554524690621417682015583648027652060096129876599674407825831985372777322383459914787640436432906242083216228264 : Int) * 487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 + (248194971053428698975273676528697964903925151779879206857857184645441670488920528268925318264112545887969325295519834893641328124672427773 : Int) * 364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095) * (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) = (2156284872330018554774079460007888511987875170532132745001693577197908343296568930329474031200620288632961734514598105595632724093850026065462140708893847 : Int) * 364592009405375785848369457351689330561863975893010427237936651784926295009033871894391224373468055037467413048017448021073185349095 * 487188158906046900821118082050404709024503225838221419368312888307035105869185300748806790032343068102213026600139359967609052604127834798928307186302976 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) = N3.frac (2156284872330018554774079460007888511987875170532132745001693577197908343296568930329474031200620288632961734514598105595632724093850026065462140708893847) (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1247725966388 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2156284872330018554774079460007888511987875170532132745001693577197908343296568930329474031200620288632961734514598105595632724093850026065462140708893847 : Int) * 1247725966388 + (1 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) * (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) = (2156284872343684685015059940649131099050427366416775704256335138041317147921464916914209290874883536992351785887572510777075272023053423155471531558614167 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 * 1247725966388 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) / q11EdgeS005G025082P00LogDown)) = N3.frac (2156284872343684685015059940649131099050427366416775704256335138041317147921464916914209290874883536992351785887572510777075272023053423155471531558614167) (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G025082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2156284872343684685015059940649131099050427366416775704256335138041317147921464916914209290874883536992351785887572510777075272023053423155471531558614167 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160) * (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Int) = (-921532972701397988052791006946594431102061972639515031667146608628034216629867474066822794737772930432407501122697842482995170043578972400830739117694788127944408380697 : Int) * 17051585561711641528739132871764164815857612904337749677890951090746228705421485526208237651132007383577455931004877598866316841144474217962490751520604160 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) / q11EdgeS005G025082P00LogDown)) + ((q11EdgeS005G025082P00LogK : Rat) * L2.lo)) = N3.frac (-921532972701397988052791006946594431102061972639515031667146608628034216629867474066822794737772930432407501122697842482995170043578972400830739117694788127944408380697) (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-623082925391 : Int) * 1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 ≤ (-921532972702702948676151240845890476190701073440405992249033259218189494292689445825895643326398224036102109515634412690380299042206714174611984803349323823779759442663 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-921532972702702948676151240845890476190701073440405992249033259218189494292689445825895643326398224036102109515634412690380299042206714174611984803349323823779759442663 : Int) * 1099511627776 < ((-623082925391 : Int)+1) * 1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogK : Rat) * L2.hi))) = N3.frac (-623082925391) 1099511627776 := root129_rdn_cert (-623082925391 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-623082925389 : Int)-1) * 1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 < (-921532972701397988052791006946594431102061972639515031667146608628034216629867474066822794737772930432407501122697842482995170043578972400830739117694788127944408380697 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-921532972701397988052791006946594431102061972639515031667146608628034216629867474066822794737772930432407501122697842482995170043578972400830739117694788127944408380697 : Int) * 1099511627776 ≤ (-623082925389 : Int) * 1626165920420803215860284125496307832322846689637923209942908391070006247083805611248801961053086031301255791759956130873328861345717832370995593216000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) / q11EdgeS005G025082P00LogDown)) + ((q11EdgeS005G025082P00LogK : Rat) * L2.lo))) = N3.frac (-623082925389) 1099511627776 := root129_rup_cert (-623082925389 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G025082P00LogPositive.lo = N3.frac (-623082925391) (1099511627776) := by simp only [q11EdgeS005G025082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G025082P00LogPositive.hi = N3.frac (-623082925389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-623082925391 : Int) * 1099511627776 = (-623082925391 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogK : Rat) * L2.hi))) = q11EdgeS005G025082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-623082925389 : Int) * 1099511627776 = (-623082925389 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P00LogY * q11EdgeS005G025082P00LogP6) / ((1 : Rat) - (q11EdgeS005G025082P00LogY ^ 2))))) + ((q11EdgeS005G025082P00LogUp - q11EdgeS005G025082P00LogDown) / q11EdgeS005G025082P00LogDown)) + ((q11EdgeS005G025082P00LogK : Rat) * L2.lo))) = q11EdgeS005G025082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G025082P00LogValue : QI := ⟨((-623082925391 : Rat) / 1099511627776), ((-623082925389 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P00LogValue_exact : logI q11EdgeS005G025082P00LogArgument = q11EdgeS005G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P00LogArgument q11EdgeS005G025082P00LogK q11EdgeS005G025082P00LogPositive q11EdgeS005G025082P00LogValue q11EdgeS005G025082P00LogK_exact q11EdgeS005G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00LogArgument = N3.frac (962550832607411348913497015295753315681592561) (1696423511711205025198814693701083714025000000) := by simp only [q11EdgeS005G025082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1696423511711205025198814693701083714025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1696423511711205025198814693701083714025000000 < (962550832607411348913497015295753315681592561 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P00LogPositive.lo = N3.frac (-623082925391) (1099511627776) := by simp only [q11EdgeS005G025082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P00LogPositive.hi = N3.frac (-623082925389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P00LogValue.lo = N3.frac (-623082925391) (1099511627776) := by simp only [q11EdgeS005G025082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P00LogValue.hi = N3.frac (-623082925389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-623082925391 : Int) * 1099511627776 = (-623082925391 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P00LogPositive.lo = q11EdgeS005G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-623082925389 : Int) * 1099511627776 = (-623082925389 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P00LogPositive.hi = q11EdgeS005G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P00AtanMagnitude : Rat := ((3700302384310222478169 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P00AtanReduced : Rat := ((3700302384310222478169 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P00AtanRatio : Rat := ((3700302384310222478169 : Rat) / 30803548413650000000000)
def q11EdgeS005G025082P00AtanDown : Rat := ((132079767019 : Rat) / 1099511627776)
def q11EdgeS005G025082P00AtanUp : Rat := ((33019941755 : Rat) / 274877906944)
def q11EdgeS005G025082P00AtanIndex : Nat := 0
theorem q11EdgeS005G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P00AtanArgument = q11EdgeS005G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P00AtanArgument = N3.frac (-3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3700302384310222478169 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P00AtanArgument) = N3.frac (3700302384310222478169) (30803548413650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3700302384310222478169) (30803548413650000000000))
  have hBridge8 : q11EdgeS005G025082P00AtanMagnitude = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3700302384310222478169 : Int) * 30803548413650000000000 = (3700302384310222478169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P00AtanArgument) = q11EdgeS005G025082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P00AtanMagnitude = q11EdgeS005G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P00AtanMagnitude = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3700302384310222478169 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P00AtanReduced = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3700302384310222478169 : Int) * 30803548413650000000000 = (3700302384310222478169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P00AtanMagnitude = q11EdgeS005G025082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P00AtanIndex_exact : atIdx q11EdgeS005G025082P00AtanReduced = q11EdgeS005G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P00AtanReduced = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (3700302384310222478169 : Int) * 8 < (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G025082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G025082P00AtanIndex]
theorem q11EdgeS005G025082P00AtanRatio_exact : (q11EdgeS005G025082P00AtanReduced - (q11EdgeS005G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P00AtanReduced * ((q11EdgeS005G025082P00AtanIndex : Rat) / 4)) = q11EdgeS005G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P00AtanReduced = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G025082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G025082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3700302384310222478169 : Int) * 1 - (0 : Int) * 30803548413650000000000) * (30803548413650000000000 : Int) = (3700302384310222478169 : Int) * 30803548413650000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P00AtanReduced - ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3700302384310222478169) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3700302384310222478169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30803548413650000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P00AtanReduced * ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P00AtanReduced * ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3700302384310222478169 : Int) * 1 * (30803548413650000000000 : Int) = (3700302384310222478169 : Int) * 30803548413650000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P00AtanReduced - ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P00AtanReduced * ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3700302384310222478169) (30803548413650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P00AtanRatio = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (30803548413650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3700302384310222478169 : Int) * 30803548413650000000000 = (3700302384310222478169 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P00AtanReduced - ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P00AtanReduced * ((q11EdgeS005G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P00AtanDown_exact : rdn q11EdgeS005G025082P00AtanRatio = q11EdgeS005G025082P00AtanDown := by
  have hBridge1 : q11EdgeS005G025082P00AtanRatio = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30803548413650000000000 : Nat) := by decide +kernel
  have hInt3 : (132079767019 : Int) * 30803548413650000000000 ≤ (3700302384310222478169 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3700302384310222478169 : Int) * 1099511627776 < ((132079767019 : Int)+1) * 30803548413650000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P00AtanRatio) = N3.frac (132079767019) 1099511627776 := root129_rdn_cert (132079767019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132079767019 : Int) * 1099511627776 = (132079767019 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P00AtanRatio) = q11EdgeS005G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P00AtanUp_exact : rup q11EdgeS005G025082P00AtanRatio = q11EdgeS005G025082P00AtanUp := by
  have hBridge1 : q11EdgeS005G025082P00AtanRatio = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (30803548413650000000000 : Nat) := by decide +kernel
  have hInt3 : ((132079767020 : Int)-1) * 30803548413650000000000 < (3700302384310222478169 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3700302384310222478169 : Int) * 1099511627776 ≤ (132079767020 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P00AtanRatio) = N3.frac (132079767020) 1099511627776 := root129_rup_cert (132079767020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P00AtanUp = N3.frac (33019941755) (274877906944) := by simp only [q11EdgeS005G025082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (132079767020 : Int) * 274877906944 = (33019941755 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P00AtanRatio) = q11EdgeS005G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P00AtanH0 : Rat := ((8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082P00AtanH1 : Rat := ((2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082P00AtanH2 : Rat := ((1211944474472137493360907905587612462556494297381627911228335521074483746893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082P00AtanH3 : Rat := ((143083921125557664246024913926214922114831620754575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082P00AtanH4 : Rat := ((13141178432058781040450687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P00AtanP1 : Rat := ((17445064855793320146361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082P00AtanP2 : Rat := ((304330287822835213833720831339932238461542321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082P00AtanP3 : Rat := ((5309061608651608403784749976566186593102740852332361562565515643881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082P00AtanP4 : Rat := ((92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082P00AtanP5 : Rat := ((1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082P00AtanP6 : Rat := ((28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082P00AtanH6_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 6 0 = q11EdgeS005G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P00AtanH5_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 5 1 = q11EdgeS005G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17445064855793320146361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH6)) = q11EdgeS005G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 5 0 q11EdgeS005G025082P00AtanH6 q11EdgeS005G025082P00AtanH5 q11EdgeS005G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e16dc1d40c8801cb : q11EdgeS005G025082P00AtanH4 = N3.frac (13141178432058781040450687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanH4_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 4 2 = q11EdgeS005G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH4 = N3.frac (13141178432058781040450687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e16dc1d40c8801cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17445064855793320146361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17445064855793320146361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH5) = N3.frac (-17445064855793320146361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17445064855793320146361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141178432058781040450687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH5)) = N3.frac (13141178432058781040450687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141178432058781040450687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141178432058781040450687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH5)) = q11EdgeS005G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 4 1 q11EdgeS005G025082P00AtanH5 q11EdgeS005G025082P00AtanH4 q11EdgeS005G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aac60dfa58534e24 : q11EdgeS005G025082P00AtanH3 = N3.frac (143083921125557664246024913926214922114831620754575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanH3_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 3 3 = q11EdgeS005G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH3 = N3.frac (143083921125557664246024913926214922114831620754575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aac60dfa58534e24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH4 = N3.frac (13141178432058781040450687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e16dc1d40c8801cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17445064855793320146361 : Int) * (13141178432058781040450687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-229248710028817808019983501813870975872243000007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH4) = N3.frac (-229248710028817808019983501813870975872243000007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-229248710028817808019983501813870975872243000007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143083921125557664246024913926214922114831620754575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH4)) = N3.frac (143083921125557664246024913926214922114831620754575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143083921125557664246024913926214922114831620754575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143083921125557664246024913926214922114831620754575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH4)) = q11EdgeS005G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 3 2 q11EdgeS005G025082P00AtanH4 q11EdgeS005G025082P00AtanH3 q11EdgeS005G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b7d1d69ab5055c9 : q11EdgeS005G025082P00AtanH2 = N3.frac (1211944474472137493360907905587612462556494297381627911228335521074483746893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanH2_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 2 4 = q11EdgeS005G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH2 = N3.frac (1211944474472137493360907905587612462556494297381627911228335521074483746893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b7d1d69ab5055c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH3 = N3.frac (143083921125557664246024913926214922114831620754575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aac60dfa58534e24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17445064855793320146361 : Int) * (143083921125557664246024913926214922114831620754575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2496108283856569408063452485446013782390408630635205349987515284260351575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH3) = N3.frac (-2496108283856569408063452485446013782390408630635205349987515284260351575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2496108283856569408063452485446013782390408630635205349987515284260351575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211944474472137493360907905587612462556494297381627911228335521074483746893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH3)) = N3.frac (1211944474472137493360907905587612462556494297381627911228335521074483746893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211944474472137493360907905587612462556494297381627911228335521074483746893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211944474472137493360907905587612462556494297381627911228335521074483746893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH3)) = q11EdgeS005G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 2 3 q11EdgeS005G025082P00AtanH3 q11EdgeS005G025082P00AtanH2 q11EdgeS005G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6cd250f5cd12504 : q11EdgeS005G025082P00AtanH1 = N3.frac (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanH1_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 1 5 = q11EdgeS005G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH1 = N3.frac (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6cd250f5cd12504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH2 = N3.frac (1211944474472137493360907905587612462556494297381627911228335521074483746893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b7d1d69ab5055c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17445064855793320146361 : Int) * (1211944474472137493360907905587612462556494297381627911228335521074483746893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-21142449958786790430027811679107707419360908807764021285086350792452694101061014391582670439006373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH2) = N3.frac (-21142449958786790430027811679107707419360908807764021285086350792452694101061014391582670439006373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-21142449958786790430027811679107707419360908807764021285086350792452694101061014391582670439006373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH2)) = N3.frac (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH2)) = q11EdgeS005G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 1 4 q11EdgeS005G025082P00AtanH2 q11EdgeS005G025082P00AtanH1 q11EdgeS005G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b68bbf459e1fb7fc : q11EdgeS005G025082P00AtanH0 = N3.frac (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanH0_exact : hsum (-q11EdgeS005G025082P00AtanDown ^ 2) 0 6 = q11EdgeS005G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge8 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (-17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P00AtanH0 = N3.frac (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b68bbf459e1fb7fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P00AtanH1 = N3.frac (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6cd250f5cd12504
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17445064855793320146361 : Int) * (2445922576529864354736222258946724984946762814514169928003746706242211089175578820884938539972738907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42669277979812584169126469938407038018261017928261611108319575555780362958820603586083208735524771410668476363651279167427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH1) = N3.frac (-42669277979812584169126469938407038018261017928261611108319575555780362958820603586083208735524771410668476363651279167427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42669277979812584169126469938407038018261017928261611108319575555780362958820603586083208735524771410668476363651279167427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH1)) = N3.frac (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P00AtanDown ^ 2)) * q11EdgeS005G025082P00AtanH1)) = q11EdgeS005G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P00AtanDown ^ 2) 0 5 q11EdgeS005G025082P00AtanH1 q11EdgeS005G025082P00AtanH0 q11EdgeS005G025082P00AtanH1_exact hBridge33
theorem q11EdgeS005G025082P00AtanP0_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e89e8c512e9d5b6c : q11EdgeS005G025082P00AtanP1 = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP1_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP1 = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e89e8c512e9d5b6c
  have hBridge2 : q11EdgeS005G025082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP0 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17445064855793320146361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17445064855793320146361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP0 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 0 q11EdgeS005G025082P00AtanP0 q11EdgeS005G025082P00AtanP1 q11EdgeS005G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1bfa8beb8c47ba79 : q11EdgeS005G025082P00AtanP2 = N3.frac (304330287822835213833720831339932238461542321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP2_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP2 = N3.frac (304330287822835213833720831339932238461542321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bfa8beb8c47ba79
  have hBridge2 : q11EdgeS005G025082P00AtanP1 = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e89e8c512e9d5b6c
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17445064855793320146361 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (304330287822835213833720831339932238461542321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP1 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (304330287822835213833720831339932238461542321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304330287822835213833720831339932238461542321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (304330287822835213833720831339932238461542321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP1 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 1 q11EdgeS005G025082P00AtanP1 q11EdgeS005G025082P00AtanP2 q11EdgeS005G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bdf56a2bd9bbd45c : q11EdgeS005G025082P00AtanP3 = N3.frac (5309061608651608403784749976566186593102740852332361562565515643881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP3_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP3 = N3.frac (5309061608651608403784749976566186593102740852332361562565515643881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf56a2bd9bbd45c
  have hBridge2 : q11EdgeS005G025082P00AtanP2 = N3.frac (304330287822835213833720831339932238461542321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1bfa8beb8c47ba79
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304330287822835213833720831339932238461542321 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5309061608651608403784749976566186593102740852332361562565515643881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP2 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (5309061608651608403784749976566186593102740852332361562565515643881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5309061608651608403784749976566186593102740852332361562565515643881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5309061608651608403784749976566186593102740852332361562565515643881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP2 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 2 q11EdgeS005G025082P00AtanP2 q11EdgeS005G025082P00AtanP3 q11EdgeS005G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23921b49ae8642f5 : q11EdgeS005G025082P00AtanP4 = N3.frac (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP4_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP4 = N3.frac (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23921b49ae8642f5
  have hBridge2 : q11EdgeS005G025082P00AtanP3 = N3.frac (5309061608651608403784749976566186593102740852332361562565515643881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf56a2bd9bbd45c
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5309061608651608403784749976566186593102740852332361562565515643881 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP3 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP3 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 3 q11EdgeS005G025082P00AtanP3 q11EdgeS005G025082P00AtanP4 q11EdgeS005G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff515a4e40e22e08 : q11EdgeS005G025082P00AtanP5 = N3.frac (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP5_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP5 = N3.frac (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff515a4e40e22e08
  have hBridge2 : q11EdgeS005G025082P00AtanP4 = N3.frac (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_23921b49ae8642f5
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92616924086329723236503050883905430754458088315439927800347123557052374431510110074067041 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP4 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP4 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 4 q11EdgeS005G025082P00AtanP4 q11EdgeS005G025082P00AtanP5 q11EdgeS005G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_174574547116fa2b : q11EdgeS005G025082P00AtanP6 = N3.frac (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanP6_exact : (q11EdgeS005G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P00AtanP6 = N3.frac (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_174574547116fa2b
  have hBridge2 : q11EdgeS005G025082P00AtanP5 = N3.frac (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff515a4e40e22e08
  have hBridge3 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132079767019 : Int) * (132079767019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445064855793320146361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P00AtanDown ^ 2) = (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanDown) := pow_two q11EdgeS005G025082P00AtanDown
  have hBridge10 : (q11EdgeS005G025082P00AtanDown ^ 2) = N3.frac (17445064855793320146361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1615708247430108512546668948312382538143275817787576679609218129424151617436323766448036558557154140516646187801 : Int) * (17445064855793320146361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P00AtanP5 * (q11EdgeS005G025082P00AtanDown ^ 2)) = N3.frac (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P00AtanP5 * (q11EdgeS005G025082P00AtanDown ^ 2)) = q11EdgeS005G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P00AtanDown ^ 2) 5 q11EdgeS005G025082P00AtanP5 q11EdgeS005G025082P00AtanP6 q11EdgeS005G025082P00AtanP5_exact hBridge19
def q11EdgeS005G025082P00AtanSeries : QI := ⟨((18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Rat) / (45045 * 2 ^ 520)), ((18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082P00AtanShifted : QI := ⟨((18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Rat) / (45045 * 2 ^ 520)), ((18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082P00AtanPositive : QI := ⟨((18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Rat) / (45045 * 2 ^ 520)), ((18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082P00AtanValue : QI := ⟨((-131449898239 : Rat) / 1099511627776), ((-131449898237 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c48a6d94856e82a7 : q11EdgeS005G025082P00AtanSeries.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88b5d0b9c970d2bb : q11EdgeS005G025082P00AtanSeries.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanSeries_exact : atser q11EdgeS005G025082P00AtanRatio = q11EdgeS005G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P00AtanRatio q11EdgeS005G025082P00AtanDown q11EdgeS005G025082P00AtanUp q11EdgeS005G025082P00AtanH0 q11EdgeS005G025082P00AtanP6 q11EdgeS005G025082P00AtanSeries
    q11EdgeS005G025082P00AtanDown_exact q11EdgeS005G025082P00AtanUp_exact q11EdgeS005G025082P00AtanH0_exact q11EdgeS005G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00AtanDown = N3.frac (132079767019) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P00AtanUp = N3.frac (33019941755) (274877906944) := by simp only [q11EdgeS005G025082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P00AtanH0 = N3.frac (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b68bbf459e1fb7fc
  have hBridge7 : q11EdgeS005G025082P00AtanP6 = N3.frac (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_174574547116fa2b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132079767019 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (132079767019 : Int) * (8904826549591325678988633461052029106534169554224997860849915094857563647329534135805637940380152814514736014521918785380413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1176147416014627945344170691084939615028239845284680804566830167054718291529248750175016165032077596032723454340343633841884412325998847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) = N3.frac (1176147416014627945344170691084939615028239845284680804566830167054718291529248750175016165032077596032723454340343633841884412325998847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132079767019 : Int) * (28186135164458403984392149504815791592397151182565882026023598622321204100249359540256710001436898349280316223015257747718142012742161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) = N3.frac (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat)) = N3.frac (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1176147416014627945344170691084939615028239845284680804566830167054718291529248750175016165032077596032723454340343633841884412325998847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) - ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat))) = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1176147416014627945344170691084939615028239845284680804566830167054718291529248750175016165032077596032723454340343633841884412325998847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3722818165687709247575096418928685972035874739912622032615436601032154010544482927881071208441232689202929853058501289000846875922540354198588059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18484374725623359730707801084291142663320701074892596378286855498298103224911009807406787476984771292058371230419387559808695021011782794761269149926028324752371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) + ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat))) = N3.frac (18484374725623359730707801084291142663320701074892596378286855498298103224911009807406787476984771292058371230419387559808695021011782794761269149926028324752371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33019941755 : Int) * 1099511627776 - (132079767019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P00AtanUp - q11EdgeS005G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18484374725623359730707801084291142663320701074892596378286855498298103224911009807406787476984771292058371230419387559808695021011782794761269149926028324752371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) + ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P00AtanUp - q11EdgeS005G025082P00AtanDown)) = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P00AtanSeries.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48a6d94856e82a7
  have hBridge52 : q11EdgeS005G025082P00AtanSeries.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88b5d0b9c970d2bb
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) - ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat))) = q11EdgeS005G025082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanH0) + ((q11EdgeS005G025082P00AtanDown * q11EdgeS005G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P00AtanUp - q11EdgeS005G025082P00AtanDown)) = q11EdgeS005G025082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_744f39bc050e7e2a : q11EdgeS005G025082P00AtanShifted.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b95130366267d6fb : q11EdgeS005G025082P00AtanShifted.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanShifted_exact : atanS q11EdgeS005G025082P00AtanReduced = q11EdgeS005G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P00AtanReduced q11EdgeS005G025082P00AtanRatio q11EdgeS005G025082P00AtanIndex q11EdgeS005G025082P00AtanSeries q11EdgeS005G025082P00AtanShifted
    q11EdgeS005G025082P00AtanIndex_exact q11EdgeS005G025082P00AtanRatio_exact q11EdgeS005G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00AtanSeries.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c48a6d94856e82a7
  have hBridge5 : q11EdgeS005G025082P00AtanSeries.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88b5d0b9c970d2bb
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G025082P00AtanSeries.lo) = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G025082P00AtanSeries.hi) = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G025082P00AtanShifted.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_744f39bc050e7e2a
  have hBridge17 : q11EdgeS005G025082P00AtanShifted.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95130366267d6fb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G025082P00AtanSeries.lo) = q11EdgeS005G025082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G025082P00AtanSeries.hi) = q11EdgeS005G025082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G025082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2c25fe177aca909 : q11EdgeS005G025082P00AtanPositive.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1df55c0c1d226e9 : q11EdgeS005G025082P00AtanPositive.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P00AtanPositive_exact : atanP q11EdgeS005G025082P00AtanMagnitude = q11EdgeS005G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P00AtanMagnitude q11EdgeS005G025082P00AtanReduced q11EdgeS005G025082P00AtanShifted q11EdgeS005G025082P00AtanPositive
    q11EdgeS005G025082P00AtanReduced_exact q11EdgeS005G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00AtanMagnitude = N3.frac (3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3700302384310222478169 : Int) * 1 ≤ (1 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P00AtanShifted.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_744f39bc050e7e2a
  have hBridge10 : q11EdgeS005G025082P00AtanShifted.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b95130366267d6fb
  have hBridge11 : q11EdgeS005G025082P00AtanPositive.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c25fe177aca909
  have hBridge12 : q11EdgeS005G025082P00AtanPositive.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1df55c0c1d226e9
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P00AtanShifted.lo = q11EdgeS005G025082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P00AtanShifted.hi = q11EdgeS005G025082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P00AtanValue_exact : atanI q11EdgeS005G025082P00AtanArgument = q11EdgeS005G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P00AtanArgument q11EdgeS005G025082P00AtanMagnitude q11EdgeS005G025082P00AtanPositive q11EdgeS005G025082P00AtanValue
    q11EdgeS005G025082P00AtanMagnitude_exact q11EdgeS005G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00AtanArgument = N3.frac (-3700302384310222478169) (30803548413650000000000) := by simp only [q11EdgeS005G025082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (30803548413650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3700302384310222478169 : Int) * 1 < (0 : Int) * 30803548413650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P00AtanPositive.lo = N3.frac (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c25fe177aca909
  have hBridge10 : q11EdgeS005G025082P00AtanPositive.hi = N3.frac (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1df55c0c1d226e9
  have hBridge11 : (-q11EdgeS005G025082P00AtanPositive.hi) = N3.frac (-18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-131449898239 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64056550751443571829427299164666596962194492445484930184599431549204374877689628837901332260305630293894509447395755359827389626280719166812419124186225850712064 rfl
  have hInt14 : (-18484374725763978894156784954353726710536734251135041981623199123788553950157334677381923819343090480470866226260281963921058782340108248825742690737650165730291 : Int) * 1099511627776 < ((-131449898239 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90555854548848085476252561582644081773756364101992665898487371710302021470384079596029017246491979920581646725918872265313690348442898943456279428000413023993855 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P00AtanPositive.hi)) = N3.frac (-131449898239) 1099511627776 := root129_rdn_cert (-131449898239 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P00AtanPositive.lo) = N3.frac (-18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-131449898237 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92422994050040206589803163104195242525229629507494048256127867935797115778985216106090292261502915213883071895277907263687895023874367527292603592480152495325183 rfl
  have hInt19 : (-18484374725597560600819585259205447245137525281106387766339261027612078249265856980113714210294555468583873487883211255926999607079006925911125945271432109503501 : Int) * 1099511627776 ≤ (-131449898237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62189411250251450715876697643115436210721227039983547826958935323709280569088492327840057245294695000593084278036720361453184950849250582976094959706486379380736 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P00AtanPositive.lo)) = N3.frac (-131449898237) 1099511627776 := root129_rup_cert (-131449898237 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P00AtanValue.lo = N3.frac (-131449898239) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P00AtanValue.hi = N3.frac (-131449898237) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-131449898239 : Int) * 1099511627776 = (-131449898239 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P00AtanPositive.hi)) = q11EdgeS005G025082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-131449898237 : Int) * 1099511627776 = (-131449898237 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P00AtanPositive.lo)) = q11EdgeS005G025082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P00 : EV := ⟨⟨((28459974421 : Rat) / 1099511627776), ((28459974423 : Rat) / 1099511627776)⟩, ⟨((-623082925391 : Rat) / 2199023255552), ((-623082925389 : Rat) / 2199023255552)⟩, ⟨((-131449898239 : Rat) / 1099511627776), ((-131449898237 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G025082P00AtU_exact : edge q11EdgeS005G025082P00U q11EdgeS005G025082Y = q11EdgeS005G025082P00 := by
  refine q11Edge082_exact q11EdgeS005G025082P00U q11EdgeS005G025082Y q11EdgeS005G025082P00LogArgument q11EdgeS005G025082P00AtanArgument q11EdgeS005G025082P00LogValue q11EdgeS005G025082P00AtanValue q11EdgeS005G025082P00
    q11EdgeS005G025082P00LogArgument_exact q11EdgeS005G025082P00AtanArgument_exact q11EdgeS005G025082P00LogValue_exact q11EdgeS005G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P00U = N3.frac (-3700302384310222478169) (41187662129710700845000) := by simp only [q11EdgeS005G025082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (41187662129710700845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3700302384310222478169 : Int) * 1 < (0 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P00LogValue.lo = N3.frac (-623082925391) (1099511627776) := by simp only [q11EdgeS005G025082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P00LogValue.hi = N3.frac (-623082925389) (1099511627776) := by simp only [q11EdgeS005G025082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-623082925391 : Int) * (2199023255552 : Int) = (-623082925391 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) = N3.frac (-623082925391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-623082925389 : Int) * (2199023255552 : Int) = (-623082925389 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) = N3.frac (-623082925389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P00AtanValue.lo = N3.frac (-131449898239) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P00AtanValue.hi = N3.frac (-131449898237) (1099511627776) := by simp only [q11EdgeS005G025082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-623082925389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2822106180941 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2822106180941) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3700302384310222478169 : Int) * (-2822106180941 : Int) * (90572626865052247076103457341440000 : Int) = (10442646230112598436451569336377029 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (10442646230112598436451569336377029) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-131449898239 : Int) * (70759864738322068028205826048 : Int) = (-6326755163085003716503671875 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.lo) = N3.frac (-6326755163085003716503671875) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10442646230112598436451569336377029 : Int) * 70759864738322068028205826048 + (-6326755163085003716503671875 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (2344399621363793679326869336377029 : Int) * 90572626865052247076103457341440000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.lo)) = N3.frac (2344399621363793679326869336377029) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-623082925391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2822106180943 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-2822106180943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3700302384310222478169 : Int) * (-2822106180943 : Int) * (90572626865052247076103457341440000 : Int) = (10442646230119999041220189781333367 : Int) * 41187662129710700845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (10442646230119999041220189781333367) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-131449898237 : Int) * (70759864738322068028205826048 : Int) = (-6326755162988742627711015625 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.hi) = N3.frac (-6326755162988742627711015625) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90572626865052247076103457341440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10442646230119999041220189781333367 : Int) * 70759864738322068028205826048 + (-6326755162988742627711015625 : Int) * 90572626865052247076103457341440000) * (90572626865052247076103457341440000 : Int) = (2344399621494408477750089781333367 : Int) * 90572626865052247076103457341440000 * 70759864738322068028205826048 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.hi)) = N3.frac (2344399621494408477750089781333367) (90572626865052247076103457341440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt79 : (28459974421 : Int) * 90572626865052247076103457341440000 ≤ (2344399621363793679326869336377029 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2344399621363793679326869336377029 : Int) * 1099511627776 < ((28459974421 : Int)+1) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.lo))) = N3.frac (28459974421) 1099511627776 := root129_rdn_cert (28459974421 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90572626865052247076103457341440000 : Nat) := by decide +kernel
  have hInt83 : ((28459974423 : Int)-1) * 90572626865052247076103457341440000 < (2344399621494408477750089781333367 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2344399621494408477750089781333367 : Int) * 1099511627776 ≤ (28459974423 : Int) * 90572626865052247076103457341440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.hi))) = N3.frac (28459974423) 1099511627776 := root129_rup_cert (28459974423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P00.g.lo = N3.frac (28459974421) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (28459974421 : Int) * 1099511627776 = (28459974421 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.lo))) = q11EdgeS005G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P00.g.hi = N3.frac (28459974423) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (28459974423 : Int) * 1099511627776 = (28459974423 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P00AtanValue.hi))) = q11EdgeS005G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P00.l.lo = N3.frac (-623082925391) (2199023255552) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-623082925391 : Int) * 2199023255552 = (-623082925391 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.lo) = q11EdgeS005G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P00.l.hi = N3.frac (-623082925389) (2199023255552) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-623082925389 : Int) * 2199023255552 = (-623082925389 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P00LogValue.hi) = q11EdgeS005G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P00.a.lo = N3.frac (-131449898239) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-131449898239 : Int) * 1099511627776 = (-131449898239 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P00AtanValue.lo = q11EdgeS005G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P00.a.hi = N3.frac (-131449898237) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-131449898237 : Int) * 1099511627776 = (-131449898237 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P00AtanValue.hi = q11EdgeS005G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P00_exact : edge (q11EdgeS005G025082X - pinnedEdge 0) q11EdgeS005G025082Y = q11EdgeS005G025082P00 := by
  rw [q11EdgeS005G025082P00U_exact]
  exact q11EdgeS005G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
