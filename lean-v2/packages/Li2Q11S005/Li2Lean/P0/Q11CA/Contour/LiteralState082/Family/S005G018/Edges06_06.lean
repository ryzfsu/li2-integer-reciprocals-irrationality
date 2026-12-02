/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G018.Coordinates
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

def q11EdgeS005G018082P06U : Rat := ((-9898835926833975899391 : Rat) / 19719906039674818205000)
def q11EdgeS005G018082P06LogArgument : Rat := ((483950249019672629409517600442897027354170881 : Rat) / 388874694213603372713468659599799422025000000)
def q11EdgeS005G018082P06AtanArgument : Rat := ((-3299611975611325299797 : Rat) / 6548649532650000000000)
theorem q11EdgeS005G018082P06U_exact : q11EdgeS005G018082X - pinnedEdge 6 = q11EdgeS005G018082P06U := by
  have hBridge1 : q11EdgeS005G018082X = N3.frac (9821070112840842305609) (19719906039674818205000) := by simp only [q11EdgeS005G018082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9821070112840842305609 : Int) * 32 - (32 : Int) * 19719906039674818205000) * (19719906039674818205000 : Int) = (-9898835926833975899391 : Int) * 19719906039674818205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082X - pinnedEdge 6) = N3.frac (-9898835926833975899391) (19719906039674818205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G018082P06U = N3.frac (-9898835926833975899391) (19719906039674818205000) := by simp only [q11EdgeS005G018082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-9898835926833975899391 : Int) * 19719906039674818205000 = (-9898835926833975899391 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G018082X - pinnedEdge 6) = q11EdgeS005G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G018082P06LogArgument_exact : q11EdgeS005G018082P06U ^ 2 + q11EdgeS005G018082Y ^ 2 = q11EdgeS005G018082P06LogArgument := by
  have hBridge1 : q11EdgeS005G018082P06U = N3.frac (-9898835926833975899391) (19719906039674818205000) := by simp only [q11EdgeS005G018082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9898835926833975899391 : Int) * (-9898835926833975899391 : Int) * (388874694213603372713468659599799422025000000 : Int) = (97986952706379058665315100442897027354170881 : Int) * 19719906039674818205000 * 19719906039674818205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06U * q11EdgeS005G018082P06U) = N3.frac (97986952706379058665315100442897027354170881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06U ^ 2) = (q11EdgeS005G018082P06U * q11EdgeS005G018082P06U) := pow_two q11EdgeS005G018082P06U
  have hBridge8 : (q11EdgeS005G018082P06U ^ 2) = N3.frac (97986952706379058665315100442897027354170881) (388874694213603372713468659599799422025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929189719590000000 : Int) * (3929189719590000000 : Int) * (15554987768544134908538746383991976881 : Int) = (15438531852531742829768100000000000000 : Int) * 3943981207934963641 * 3943981207934963641 := by decide +kernel
  have hBridge14 : (q11EdgeS005G018082Y * q11EdgeS005G018082Y) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G018082Y ^ 2) = (q11EdgeS005G018082Y * q11EdgeS005G018082Y) := pow_two q11EdgeS005G018082Y
  have hBridge16 : (q11EdgeS005G018082Y ^ 2) = N3.frac (15438531852531742829768100000000000000) (15554987768544134908538746383991976881) := hBridge15.trans hBridge14
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15554987768544134908538746383991976881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((97986952706379058665315100442897027354170881 : Int) * 15554987768544134908538746383991976881 + (15438531852531742829768100000000000000 : Int) * 388874694213603372713468659599799422025000000) * (388874694213603372713468659599799422025000000 : Int) = (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 * 15554987768544134908538746383991976881 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G018082P06U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G018082P06LogArgument = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 = (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G018082P06U ^ 2) + (q11EdgeS005G018082Y ^ 2)) = q11EdgeS005G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G018082P06AtanArgument_exact : q11EdgeS005G018082P06U / q11EdgeS005G018082Y = q11EdgeS005G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G018082P06U = N3.frac (-9898835926833975899391) (19719906039674818205000) := by simp only [q11EdgeS005G018082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929189719590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9898835926833975899391 : Int) * 3943981207934963641 * (6548649532650000000000 : Int) = (-3299611975611325299797 : Int) * 19719906039674818205000 * (3929189719590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06U / q11EdgeS005G018082Y) = N3.frac (-3299611975611325299797) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G018082P06AtanArgument = N3.frac (-3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3299611975611325299797 : Int) * 6548649532650000000000 = (-3299611975611325299797 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P06U / q11EdgeS005G018082Y) = q11EdgeS005G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G018082P06LogK : Int := 0
def q11EdgeS005G018082P06LogDown : Rat := ((1368330040447 : Rat) / 1099511627776)
def q11EdgeS005G018082P06LogUp : Rat := ((10690078441 : Rat) / 8589934592)
def q11EdgeS005G018082P06LogY : Rat := ((268818412671 : Rat) / 2467841668223)
theorem q11EdgeS005G018082P06LogK_exact : logRed q11EdgeS005G018082P06LogArgument = q11EdgeS005G018082P06LogK := by
  have hBridge1 : q11EdgeS005G018082P06LogArgument = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (388874694213603372713468659599799422025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (32397284438177618210764418108809850337891521 : Int) * 483950249019672629409517600442897027354170881 + (-40318061588253282620218852323854696362402427 : Int) * 388874694213603372713468659599799422025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G018082P06LogArgument.num = (483950249019672629409517600442897027354170881 : Int) ∧ q11EdgeS005G018082P06LogArgument.den = (388874694213603372713468659599799422025000000 : Nat) := N3.canonical hInt2 (32397284438177618210764418108809850337891521) (-40318061588253282620218852323854696362402427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 483950249019672629409517600442897027354170881 := by decide +kernel
  have hInt6 : (483950249019672629409517600442897027354170881 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 483950249019672629409517600442897027354170881 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 388874694213603372713468659599799422025000000 := by decide +kernel
  have hInt9 : (388874694213603372713468659599799422025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 388874694213603372713468659599799422025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (483950249019672629409517600442897027354170881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P06LogArgument / pow2z (0 : Int)) = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (483950249019672629409517600442897027354170881 : Int) * 3 ≤ (4 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G018082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 388874694213603372713468659599799422025000000 ≤ (483950249019672629409517600442897027354170881 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G018082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G018082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 483950249019672629409517600442897027354170881 : Int) - (Nat.log2 388874694213603372713468659599799422025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G018082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G018082P06LogDown_exact : rdn (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK) = q11EdgeS005G018082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogArgument = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (483950249019672629409517600442897027354170881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK) = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : (1368330040447 : Int) * 388874694213603372713468659599799422025000000 ≤ (483950249019672629409517600442897027354170881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (483950249019672629409517600442897027354170881 : Int) * 1099511627776 < ((1368330040447 : Int)+1) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK)) = N3.frac (1368330040447) 1099511627776 := root129_rdn_cert (1368330040447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P06LogDown = N3.frac (1368330040447) (1099511627776) := by simp only [q11EdgeS005G018082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1368330040447 : Int) * 1099511627776 = (1368330040447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK)) = q11EdgeS005G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P06LogUp_exact : rup (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK) = q11EdgeS005G018082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G018082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G018082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogArgument = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (388874694213603372713468659599799422025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (483950249019672629409517600442897027354170881 : Int) * 1 * (388874694213603372713468659599799422025000000 : Int) = (483950249019672629409517600442897027354170881 : Int) * 388874694213603372713468659599799422025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK) = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (388874694213603372713468659599799422025000000 : Nat) := by decide +kernel
  have hInt17 : ((1368330040448 : Int)-1) * 388874694213603372713468659599799422025000000 < (483950249019672629409517600442897027354170881 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (483950249019672629409517600442897027354170881 : Int) * 1099511627776 ≤ (1368330040448 : Int) * 388874694213603372713468659599799422025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK)) = N3.frac (1368330040448) 1099511627776 := root129_rup_cert (1368330040448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G018082P06LogUp = N3.frac (10690078441) (8589934592) := by simp only [q11EdgeS005G018082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1368330040448 : Int) * 8589934592 = (10690078441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G018082P06LogArgument / pow2z q11EdgeS005G018082P06LogK)) = q11EdgeS005G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G018082P06LogY_exact : logCoordinate q11EdgeS005G018082P06LogDown = q11EdgeS005G018082P06LogY := by
  have hBridge1 : q11EdgeS005G018082P06LogDown = N3.frac (1368330040447) (1099511627776) := by simp only [q11EdgeS005G018082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1368330040447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (268818412671 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G018082P06LogDown - (1 : Rat)) = N3.frac (268818412671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1368330040447 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2467841668223 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G018082P06LogDown + (1 : Rat)) = N3.frac (2467841668223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (268818412671 : Int) * 1099511627776 * (2467841668223 : Int) = (268818412671 : Int) * 1099511627776 * (2467841668223 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G018082P06LogDown - (1 : Rat)) / (q11EdgeS005G018082P06LogDown + (1 : Rat))) = N3.frac (268818412671) (2467841668223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G018082P06LogDown = ((q11EdgeS005G018082P06LogDown - (1 : Rat)) / (q11EdgeS005G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G018082P06LogDown = N3.frac (268818412671) (2467841668223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (268818412671 : Int) * 2467841668223 = (268818412671 : Int) * 2467841668223 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G018082P06LogDown = q11EdgeS005G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G018082P06LogH0 : Rat := ((3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628 : Rat) / 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865)
def q11EdgeS005G018082P06LogH1 : Rat := ((533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329 : Rat) / 1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555)
def q11EdgeS005G018082P06LogH2 : Rat := ((17542591856863130883420265687945637203064196261206967439995207769108673119328 : Rat) / 86969001966907759627053916932368896517804731223086112279588218822164621723265)
def q11EdgeS005G018082P06LogH3 : Rat := ((411803455415201892085428564973386876854957814196535 : Rat) / 2856011135031924500409063320229807796175373919802957)
def q11EdgeS005G018082P06LogH4 : Rat := ((67643037544513080167943188 : Rat) / 602934007442350281189795171)
def q11EdgeS005G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P06LogP1 : Rat := ((72263338990956053354241 : Rat) / 6090242499417679607977729)
def q11EdgeS005G018082P06LogP2 : Rat := ((5221990162121829435361001912329335467032686081 : Rat) / 37091053701713305200117705457529971378900959997441)
def q11EdgeS005G018082P06LogP3 : Rat := ((377358445292847319376762452634057202348617840268276723992924043019521 : Rat) / 225893511602357817213127056967191939007285016163860031895034334603024991489)
def q11EdgeS005G018082P06LogP4 : Rat := ((27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561 : Rat) / 1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481)
def q11EdgeS005G018082P06LogP5 : Rat := ((1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201 : Rat) / 8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649)
def q11EdgeS005G018082P06LogP6 : Rat := ((142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441 : Rat) / 51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121)
theorem q11EdgeS005G018082P06LogH6_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 6 0 = q11EdgeS005G018082P06LogH6 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G018082P06LogH5_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 5 1 = q11EdgeS005G018082P06LogH5 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6090242499417679607977729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH6)) = q11EdgeS005G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 5 0 q11EdgeS005G018082P06LogH6 q11EdgeS005G018082P06LogH5 q11EdgeS005G018082P06LogH6_exact hBridge32
theorem q11EdgeS005G018082P06LogH4_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 4 2 = q11EdgeS005G018082P06LogH4 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH4 = N3.frac (67643037544513080167943188) (602934007442350281189795171) := by simp only [q11EdgeS005G018082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66992667493594475687755019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (1 : Int) * (66992667493594475687755019 : Int) = (72263338990956053354241 : Int) * 6090242499417679607977729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH5) = N3.frac (72263338990956053354241) (66992667493594475687755019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66992667493594475687755019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (602934007442350281189795171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66992667493594475687755019 + (72263338990956053354241 : Int) * 9) * (602934007442350281189795171 : Int) = (67643037544513080167943188 : Int) * 9 * 66992667493594475687755019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH5)) = N3.frac (67643037544513080167943188) (602934007442350281189795171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602934007442350281189795171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (602934007442350281189795171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67643037544513080167943188 : Int) * 602934007442350281189795171 = (67643037544513080167943188 : Int) * 602934007442350281189795171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH5)) = q11EdgeS005G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 4 1 q11EdgeS005G018082P06LogH5 q11EdgeS005G018082P06LogH4 q11EdgeS005G018082P06LogH5_exact hBridge32
theorem q11EdgeS005G018082P06LogH3_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 3 3 = q11EdgeS005G018082P06LogH3 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH3 = N3.frac (411803455415201892085428564973386876854957814196535) (2856011135031924500409063320229807796175373919802957) := by simp only [q11EdgeS005G018082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH4 = N3.frac (67643037544513080167943188) (602934007442350281189795171) := by simp only [q11EdgeS005G018082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (602934007442350281189795171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (408001590718846357201294760032829685167910559971851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (67643037544513080167943188 : Int) * (408001590718846357201294760032829685167910559971851 : Int) = (543123528050790697733400705793884526721036317812 : Int) * 6090242499417679607977729 * 602934007442350281189795171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH4) = N3.frac (543123528050790697733400705793884526721036317812) (408001590718846357201294760032829685167910559971851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (408001590718846357201294760032829685167910559971851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2856011135031924500409063320229807796175373919802957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 408001590718846357201294760032829685167910559971851 + (543123528050790697733400705793884526721036317812 : Int) * 7) * (2856011135031924500409063320229807796175373919802957 : Int) = (411803455415201892085428564973386876854957814196535 : Int) * 7 * 408001590718846357201294760032829685167910559971851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH4)) = N3.frac (411803455415201892085428564973386876854957814196535) (2856011135031924500409063320229807796175373919802957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2856011135031924500409063320229807796175373919802957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2856011135031924500409063320229807796175373919802957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (411803455415201892085428564973386876854957814196535 : Int) * 2856011135031924500409063320229807796175373919802957 = (411803455415201892085428564973386876854957814196535 : Int) * 2856011135031924500409063320229807796175373919802957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH4)) = q11EdgeS005G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 3 2 q11EdgeS005G018082P06LogH4 q11EdgeS005G018082P06LogH3 q11EdgeS005G018082P06LogH4_exact hBridge32
theorem q11EdgeS005G018082P06LogH2_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 2 4 = q11EdgeS005G018082P06LogH2 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH2 = N3.frac (17542591856863130883420265687945637203064196261206967439995207769108673119328) (86969001966907759627053916932368896517804731223086112279588218822164621723265) := by simp only [q11EdgeS005G018082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH3 = N3.frac (411803455415201892085428564973386876854957814196535) (2856011135031924500409063320229807796175373919802957) := by simp only [q11EdgeS005G018082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2856011135031924500409063320229807796175373919802957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17393800393381551925410783386473779303560946244617222455917643764432924344653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (411803455415201892085428564973386876854957814196535 : Int) * (17393800393381551925410783386473779303560946244617222455917643764432924344653 : Int) = (29758292696315791601896460294371579900650003317948996815512800935149754935 : Int) * 6090242499417679607977729 * 2856011135031924500409063320229807796175373919802957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH3) = N3.frac (29758292696315791601896460294371579900650003317948996815512800935149754935) (17393800393381551925410783386473779303560946244617222455917643764432924344653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17393800393381551925410783386473779303560946244617222455917643764432924344653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (86969001966907759627053916932368896517804731223086112279588218822164621723265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17393800393381551925410783386473779303560946244617222455917643764432924344653 + (29758292696315791601896460294371579900650003317948996815512800935149754935 : Int) * 5) * (86969001966907759627053916932368896517804731223086112279588218822164621723265 : Int) = (17542591856863130883420265687945637203064196261206967439995207769108673119328 : Int) * 5 * 17393800393381551925410783386473779303560946244617222455917643764432924344653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH3)) = N3.frac (17542591856863130883420265687945637203064196261206967439995207769108673119328) (86969001966907759627053916932368896517804731223086112279588218822164621723265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86969001966907759627053916932368896517804731223086112279588218822164621723265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (86969001966907759627053916932368896517804731223086112279588218822164621723265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17542591856863130883420265687945637203064196261206967439995207769108673119328 : Int) * 86969001966907759627053916932368896517804731223086112279588218822164621723265 = (17542591856863130883420265687945637203064196261206967439995207769108673119328 : Int) * 86969001966907759627053916932368896517804731223086112279588218822164621723265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH3)) = q11EdgeS005G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 2 3 q11EdgeS005G018082P06LogH3 q11EdgeS005G018082P06LogH2 q11EdgeS005G018082P06LogH3_exact hBridge32
theorem q11EdgeS005G018082P06LogH1_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 1 5 = q11EdgeS005G018082P06LogH1 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH1 = N3.frac (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329) (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555) := by simp only [q11EdgeS005G018082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH2 = N3.frac (17542591856863130883420265687945637203064196261206967439995207769108673119328) (86969001966907759627053916932368896517804731223086112279588218822164621723265) := by simp only [q11EdgeS005G018082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (86969001966907759627053916932368896517804731223086112279588218822164621723265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (17542591856863130883420265687945637203064196261206967439995207769108673119328 : Int) * (529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185 : Int) = (1267686262132485638848171678881420080442019309003941277145045835602708787055722034597298366847870048 : Int) * 6090242499417679607977729 * 86969001966907759627053916932368896517804731223086112279588218822164621723265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH2) = N3.frac (1267686262132485638848171678881420080442019309003941277145045835602708787055722034597298366847870048) (529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185 + (1267686262132485638848171678881420080442019309003941277145045835602708787055722034597298366847870048 : Int) * 3) * (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 : Int) = (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329 : Int) * 3 * 529662311910801407941312530436309865822989769703059748405289879248571745225768351730688181389721165185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH2)) = N3.frac (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329) (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329 : Int) * 1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 = (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329 : Int) * 1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH2)) = q11EdgeS005G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 1 4 q11EdgeS005G018082P06LogH2 q11EdgeS005G018082P06LogH1 q11EdgeS005G018082P06LogH2_exact hBridge32
theorem q11EdgeS005G018082P06LogH0_exact : hsum (q11EdgeS005G018082P06LogY ^ 2) 0 6 = q11EdgeS005G018082P06LogH0 := by
  have hBridge1 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge6 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge8 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G018082P06LogH0 = N3.frac (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628) (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865) := by simp only [q11EdgeS005G018082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G018082P06LogH1 = N3.frac (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329) (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555) := by simp only [q11EdgeS005G018082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (72263338990956053354241 : Int) * (533465370697198864857857045472954126064315827630071572236725016755379871586935517834480076490264775329 : Int) * (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) = (12849996307542571857230999096487433592170847016975060084535749441854422349954376144452350010425655282742839887648500238106763 : Int) * 6090242499417679607977729 * 1588986935732404223823937591308929597468969309109179245215869637745715235677305055192064544169163495555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH1) = N3.frac (12849996307542571857230999096487433592170847016975060084535749441854422349954376144452350010425655282742839887648500238106763) (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 + (12849996307542571857230999096487433592170847016975060084535749441854422349954376144452350010425655282742839887648500238106763 : Int) * 1) * (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) = (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628 : Int) * 1 * 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH1)) = N3.frac (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628) (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628 : Int) * 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 = (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628 : Int) * 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G018082P06LogY ^ 2) * q11EdgeS005G018082P06LogH1)) = q11EdgeS005G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 0 5 q11EdgeS005G018082P06LogH1 q11EdgeS005G018082P06LogH0 q11EdgeS005G018082P06LogH1_exact hBridge32
theorem q11EdgeS005G018082P06LogP0_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P06LogP0 := by
  have hBridge1 : q11EdgeS005G018082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G018082P06LogP1_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P06LogP1 := by
  have hBridge1 : q11EdgeS005G018082P06LogP1 = N3.frac (72263338990956053354241) (6090242499417679607977729) := by simp only [q11EdgeS005G018082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (72263338990956053354241 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 1 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP0 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72263338990956053354241 : Int) * 6090242499417679607977729 = (72263338990956053354241 : Int) * 6090242499417679607977729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP0 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 0 q11EdgeS005G018082P06LogP0 q11EdgeS005G018082P06LogP1 q11EdgeS005G018082P06LogP0_exact hBridge19
theorem q11EdgeS005G018082P06LogP2_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P06LogP2 := by
  have hBridge1 : q11EdgeS005G018082P06LogP2 = N3.frac (5221990162121829435361001912329335467032686081) (37091053701713305200117705457529971378900959997441) := by simp only [q11EdgeS005G018082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP1 = N3.frac (72263338990956053354241) (6090242499417679607977729) := by simp only [q11EdgeS005G018082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37091053701713305200117705457529971378900959997441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (72263338990956053354241 : Int) * (72263338990956053354241 : Int) * (37091053701713305200117705457529971378900959997441 : Int) = (5221990162121829435361001912329335467032686081 : Int) * 6090242499417679607977729 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP1 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (5221990162121829435361001912329335467032686081) (37091053701713305200117705457529971378900959997441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37091053701713305200117705457529971378900959997441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37091053701713305200117705457529971378900959997441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5221990162121829435361001912329335467032686081 : Int) * 37091053701713305200117705457529971378900959997441 = (5221990162121829435361001912329335467032686081 : Int) * 37091053701713305200117705457529971378900959997441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP1 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 1 q11EdgeS005G018082P06LogP1 q11EdgeS005G018082P06LogP2 q11EdgeS005G018082P06LogP1_exact hBridge19
theorem q11EdgeS005G018082P06LogP3_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P06LogP3 := by
  have hBridge1 : q11EdgeS005G018082P06LogP3 = N3.frac (377358445292847319376762452634057202348617840268276723992924043019521) (225893511602357817213127056967191939007285016163860031895034334603024991489) := by simp only [q11EdgeS005G018082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP2 = N3.frac (5221990162121829435361001912329335467032686081) (37091053701713305200117705457529971378900959997441) := by simp only [q11EdgeS005G018082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (37091053701713305200117705457529971378900959997441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (225893511602357817213127056967191939007285016163860031895034334603024991489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5221990162121829435361001912329335467032686081 : Int) * (72263338990956053354241 : Int) * (225893511602357817213127056967191939007285016163860031895034334603024991489 : Int) = (377358445292847319376762452634057202348617840268276723992924043019521 : Int) * 37091053701713305200117705457529971378900959997441 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP2 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (377358445292847319376762452634057202348617840268276723992924043019521) (225893511602357817213127056967191939007285016163860031895034334603024991489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225893511602357817213127056967191939007285016163860031895034334603024991489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (225893511602357817213127056967191939007285016163860031895034334603024991489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (377358445292847319376762452634057202348617840268276723992924043019521 : Int) * 225893511602357817213127056967191939007285016163860031895034334603024991489 = (377358445292847319376762452634057202348617840268276723992924043019521 : Int) * 225893511602357817213127056967191939007285016163860031895034334603024991489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP2 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 2 q11EdgeS005G018082P06LogP2 q11EdgeS005G018082P06LogP3 q11EdgeS005G018082P06LogP2_exact hBridge19
theorem q11EdgeS005G018082P06LogP4_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P06LogP4 := by
  have hBridge1 : q11EdgeS005G018082P06LogP4 = N3.frac (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561) (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481) := by simp only [q11EdgeS005G018082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP3 = N3.frac (377358445292847319376762452634057202348617840268276723992924043019521) (225893511602357817213127056967191939007285016163860031895034334603024991489) := by simp only [q11EdgeS005G018082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (225893511602357817213127056967191939007285016163860031895034334603024991489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (377358445292847319376762452634057202348617840268276723992924043019521 : Int) * (72263338990956053354241 : Int) * (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 : Int) = (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561 : Int) * 225893511602357817213127056967191939007285016163860031895034334603024991489 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP3 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561) (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561 : Int) * 1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 = (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561 : Int) * 1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP3 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 3 q11EdgeS005G018082P06LogP3 q11EdgeS005G018082P06LogP4 q11EdgeS005G018082P06LogP3_exact hBridge19
theorem q11EdgeS005G018082P06LogP5_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P06LogP5 := by
  have hBridge1 : q11EdgeS005G018082P06LogP5 = N3.frac (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201) (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649) := by simp only [q11EdgeS005G018082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP4 = N3.frac (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561) (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481) := by simp only [q11EdgeS005G018082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27269181253297170469809176220614333168841051423286213998246075603319211204502138033891138561 : Int) * (72263338990956053354241 : Int) * (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 : Int) = (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201 : Int) * 1375746264703380280367045533600804846293479921306648697156597088957329208378619095404384886726548481 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP4 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201) (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201 : Int) * 8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 = (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201 : Int) * 8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP4 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 4 q11EdgeS005G018082P06LogP4 q11EdgeS005G018082P06LogP5 q11EdgeS005G018082P06LogP4_exact hBridge19
theorem q11EdgeS005G018082P06LogP6_exact : (q11EdgeS005G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P06LogP6 := by
  have hBridge1 : q11EdgeS005G018082P06LogP6 = N3.frac (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441) (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121) := by simp only [q11EdgeS005G018082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G018082P06LogP5 = N3.frac (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201) (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649) := by simp only [q11EdgeS005G018082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge8 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge10 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge9.trans hBridge8
  have hInt11 : (8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1970562088912837277072258617911316020581681193064665651748749378747821816721812424547946033458361397348290547987201 : Int) * (72263338990956053354241 : Int) * (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 : Int) = (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441 : Int) * 8378628369711651372968048894521182867870194568950464928441517833682267755996756716479083688645344405665412135924788486779649 * 6090242499417679607977729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G018082P06LogP5 * (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441) (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441 : Int) * 51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 = (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441 : Int) * 51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G018082P06LogP5 * (q11EdgeS005G018082P06LogY ^ 2)) = q11EdgeS005G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06LogY ^ 2) 5 q11EdgeS005G018082P06LogP5 q11EdgeS005G018082P06LogP6 q11EdgeS005G018082P06LogP5_exact hBridge19
def q11EdgeS005G018082P06LogPositive : QI := ⟨((120245308105 : Rat) / 549755813888), ((240490616213 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P06LogPositive_exact : logPos q11EdgeS005G018082P06LogArgument q11EdgeS005G018082P06LogK = q11EdgeS005G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G018082P06LogArgument q11EdgeS005G018082P06LogK q11EdgeS005G018082P06LogDown q11EdgeS005G018082P06LogUp q11EdgeS005G018082P06LogY q11EdgeS005G018082P06LogH0 q11EdgeS005G018082P06LogP6 q11EdgeS005G018082P06LogPositive
    q11EdgeS005G018082P06LogDown_exact q11EdgeS005G018082P06LogUp_exact q11EdgeS005G018082P06LogY_exact q11EdgeS005G018082P06LogH0_exact q11EdgeS005G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06LogDown = N3.frac (1368330040447) (1099511627776) := by simp only [q11EdgeS005G018082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P06LogUp = N3.frac (10690078441) (8589934592) := by simp only [q11EdgeS005G018082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P06LogY = N3.frac (268818412671) (2467841668223) := by simp only [q11EdgeS005G018082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G018082P06LogH0 = N3.frac (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628) (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865) := by simp only [q11EdgeS005G018082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P06LogP6 = N3.frac (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441) (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121) := by simp only [q11EdgeS005G018082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1368330040447 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2467841668223 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2467841668223 ≤ (268818412671 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G018082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (268818412671 : Int) * (3238621918646528350449929823487142837722195756062904057534520115409527508408705711988899570138883251463926512218692067648271628 : Int) * (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) = (870601203412068247892750143813156951613527204409562593172994955212108911920537874614426876816768826675120062031622088040947330975604998388 : Int) * 2467841668223 * 3225771922338985778592698824390655404130024909045928997449984365967673086058751335844447220128457596181183672331043567410164865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0) = N3.frac (870601203412068247892750143813156951613527204409562593172994955212108911920537874614426876816768826675120062031622088040947330975604998388) (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (870601203412068247892750143813156951613527204409562593172994955212108911920537874614426876816768826675120062031622088040947330975604998388 : Int) * (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) = (1741202406824136495785500287626313903227054408819125186345989910424217823841075749228853753633537653350240124063244176081894661951209996776 : Int) * 1 * 7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) = N3.frac (1741202406824136495785500287626313903227054408819125186345989910424217823841075749228853753633537653350240124063244176081894661951209996776) (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (125928725010729236325028577689957888511162315111264138515273200973321995906870334280248762231795729026091344218904506820498451314599995805842190205584914261305983 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (268818412671 : Int) * (142399396233834843210626448986903469288095777521487247479877542967777321896814701730651508835305344239924524593554393025597589487187069441 : Int) * (125928725010729236325028577689957888511162315111264138515273200973321995906870334280248762231795729026091344218904506820498451314599995805842190205584914261305983 : Int) = (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 2467841668223 * 51027878584044565779973952332594984428714830170239564731796147806242266165544907610066436334582107284315265194113013364604251967064707012308522437121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) = N3.frac (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911) (125928725010729236325028577689957888511162315111264138515273200973321995906870334280248762231795729026091344218904506820498451314599995805842190205584914261305983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2467841668223 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (268818412671 : Int) * (268818412671 : Int) * (6090242499417679607977729 : Int) = (72263338990956053354241 : Int) * 2467841668223 * 2467841668223 := by decide +kernel
  have hBridge36 : (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) = N3.frac (72263338990956053354241) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G018082P06LogY ^ 2) = (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogY) := pow_two q11EdgeS005G018082P06LogY
  have hBridge38 : (q11EdgeS005G018082P06LogY ^ 2) = N3.frac (72263338990956053354241) (6090242499417679607977729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6090242499417679607977729 - (72263338990956053354241 : Int) * 1) * (6090242499417679607977729 : Int) = (6017979160426723554623488 : Int) * 1 * 6090242499417679607977729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2)) = N3.frac (6017979160426723554623488) (6090242499417679607977729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (125928725010729236325028577689957888511162315111264138515273200973321995906870334280248762231795729026091344218904506820498451314599995805842190205584914261305983 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6090242499417679607977729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (124434526685289926654480976047393163859075257090929386182316684132807376629760932806999750127411100958958886286519198523259414274724095657778154007570762250059776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6017979160426723554623488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 6090242499417679607977729 * (124434526685289926654480976047393163859075257090929386182316684132807376629760932806999750127411100958958886286519198523259414274724095657778154007570762250059776 : Int) = (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 125928725010729236325028577689957888511162315111264138515273200973321995906870334280248762231795729026091344218904506820498451314599995805842190205584914261305983 * (6017979160426723554623488 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))) = N3.frac (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911) (124434526685289926654480976047393163859075257090929386182316684132807376629760932806999750127411100958958886286519198523259414274724095657778154007570762250059776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (124434526685289926654480976047393163859075257090929386182316684132807376629760932806999750127411100958958886286519198523259414274724095657778154007570762250059776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * (62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 : Int) = (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 1 * 124434526685289926654480976047393163859075257090929386182316684132807376629760932806999750127411100958958886286519198523259414274724095657778154007570762250059776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2)))) = N3.frac (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911) (62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G018082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G018082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G018082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((10690078441 : Int) * 1099511627776 - (1368330040447 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1368330040447 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1368330040447 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1368330040447 : Int) = (1 : Int) * 1099511627776 * (1368330040447 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) / q11EdgeS005G018082P06LogDown) = N3.frac (1) (1368330040447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1741202406824136495785500287626313903227054408819125186345989910424217823841075749228853753633537653350240124063244176081894661951209996776 : Int) * 62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 - (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895) * (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) = (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609 : Int) * 7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 * 62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) = N3.frac (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609) (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G018082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609 : Int) * 1 + (0 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) * (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) = (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogK : Rat) * L2.lo)) = N3.frac (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609) (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1741202406824136495785500287626313903227054408819125186345989910424217823841075749228853753633537653350240124063244176081894661951209996776 : Int) * 62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 + (38279579660888258095052763336188746681528905309543764462709626114057498173293138970250055191777914602179743686083593371040017077149504899965871286911 : Int) * 7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895) * (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) = (5239259899190991286665210352265507742447884205720304383563764135536893923846410859582124087253335143633330706013998986598099942946369690294718775174096500632398079 : Int) * 7960694362131956263952078388032045953980570915542449260393779330714931296388727540838690364153087698515688788088211964507994416129061584895 * 62217263342644963327240488023696581929537628545464693091158342066403688314880466403499875063705550479479443143259599261629707137362047828889077003785381125029888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) = N3.frac (5239259899190991286665210352265507742447884205720304383563764135536893923846410859582124087253335143633330706013998986598099942946369690294718775174096500632398079) (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1368330040447 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((5239259899190991286665210352265507742447884205720304383563764135536893923846410859582124087253335143633330706013998986598099942946369690294718775174096500632398079 : Int) * 1368330040447 + (1 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) * (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) = (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 * 1368330040447 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) / q11EdgeS005G018082P06LogDown)) = N3.frac (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119) (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G018082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119 : Int) * 1 + (0 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) * (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Int) = (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) / q11EdgeS005G018082P06LogDown)) + ((q11EdgeS005G018082P06LogK : Rat) * L2.hi)) = N3.frac (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119) (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Nat) := by decide +kernel
  have hInt113 : (240490616210 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 ≤ (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (5239259899161516010326326393532317114679018870775527126475415436900607511738586585988688370246242601135661711770320583959815576050668877145313656401122779741476609 : Int) * 1099511627776 < ((240490616210 : Int)+1) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogK : Rat) * L2.lo))) = N3.frac (240490616210) 1099511627776 := root129_rdn_cert (240490616210 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 : Nat) := by decide +kernel
  have hInt117 : ((240490616213 : Int)-1) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 < (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (5239259899208497038697880218756478120886451135728530008191815897545536827043728695469164838711104963550390721324101919635029348258716697653605141598311004360485119 : Int) * 1099511627776 ≤ (240490616213 : Int) * 23953646386918310880987587889123184042871986990003906840095961695565420001228979565347451899526636934599585610154945715727437247884388414122294646457371733136506880 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) / q11EdgeS005G018082P06LogDown)) + ((q11EdgeS005G018082P06LogK : Rat) * L2.hi))) = N3.frac (240490616213) 1099511627776 := root129_rup_cert (240490616213 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G018082P06LogPositive.lo = N3.frac (120245308105) (549755813888) := by simp only [q11EdgeS005G018082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G018082P06LogPositive.hi = N3.frac (240490616213) (1099511627776) := by simp only [q11EdgeS005G018082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (240490616210 : Int) * 549755813888 = (120245308105 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogK : Rat) * L2.lo))) = q11EdgeS005G018082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (240490616213 : Int) * 1099511627776 = (240490616213 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G018082P06LogY * q11EdgeS005G018082P06LogP6) / ((1 : Rat) - (q11EdgeS005G018082P06LogY ^ 2))))) + ((q11EdgeS005G018082P06LogUp - q11EdgeS005G018082P06LogDown) / q11EdgeS005G018082P06LogDown)) + ((q11EdgeS005G018082P06LogK : Rat) * L2.hi))) = q11EdgeS005G018082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G018082P06LogValue : QI := ⟨((120245308105 : Rat) / 549755813888), ((240490616213 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G018082P06LogValue_exact : logI q11EdgeS005G018082P06LogArgument = q11EdgeS005G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G018082P06LogArgument q11EdgeS005G018082P06LogK q11EdgeS005G018082P06LogPositive q11EdgeS005G018082P06LogValue q11EdgeS005G018082P06LogK_exact q11EdgeS005G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06LogArgument = N3.frac (483950249019672629409517600442897027354170881) (388874694213603372713468659599799422025000000) := by simp only [q11EdgeS005G018082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (388874694213603372713468659599799422025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 388874694213603372713468659599799422025000000 < (483950249019672629409517600442897027354170881 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P06LogPositive.lo = N3.frac (120245308105) (549755813888) := by simp only [q11EdgeS005G018082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G018082P06LogPositive.hi = N3.frac (240490616213) (1099511627776) := by simp only [q11EdgeS005G018082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G018082P06LogValue.lo = N3.frac (120245308105) (549755813888) := by simp only [q11EdgeS005G018082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G018082P06LogValue.hi = N3.frac (240490616213) (1099511627776) := by simp only [q11EdgeS005G018082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (120245308105 : Int) * 549755813888 = (120245308105 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G018082P06LogPositive.lo = q11EdgeS005G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (240490616213 : Int) * 1099511627776 = (240490616213 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G018082P06LogPositive.hi = q11EdgeS005G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G018082P06AtanMagnitude : Rat := ((3299611975611325299797 : Rat) / 6548649532650000000000)
def q11EdgeS005G018082P06AtanReduced : Rat := ((3299611975611325299797 : Rat) / 6548649532650000000000)
def q11EdgeS005G018082P06AtanRatio : Rat := ((50574418572650599594 : Rat) / 16396911040911325299797)
def q11EdgeS005G018082P06AtanDown : Rat := ((3391319325 : Rat) / 1099511627776)
def q11EdgeS005G018082P06AtanUp : Rat := ((1695659663 : Rat) / 549755813888)
def q11EdgeS005G018082P06AtanIndex : Nat := 2
theorem q11EdgeS005G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G018082P06AtanArgument = q11EdgeS005G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G018082P06AtanArgument = N3.frac (-3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3299611975611325299797 : Int) * 1 < (0 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G018082P06AtanArgument) = N3.frac (3299611975611325299797) (6548649532650000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3299611975611325299797) (6548649532650000000000))
  have hBridge8 : q11EdgeS005G018082P06AtanMagnitude = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3299611975611325299797 : Int) * 6548649532650000000000 = (3299611975611325299797 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G018082P06AtanArgument) = q11EdgeS005G018082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G018082P06AtanMagnitude = q11EdgeS005G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G018082P06AtanMagnitude = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3299611975611325299797 : Int) * 1 ≤ (1 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G018082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G018082P06AtanReduced = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3299611975611325299797 : Int) * 6548649532650000000000 = (3299611975611325299797 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G018082P06AtanMagnitude = q11EdgeS005G018082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G018082P06AtanIndex_exact : atIdx q11EdgeS005G018082P06AtanReduced = q11EdgeS005G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G018082P06AtanReduced = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6548649532650000000000 ≤ (3299611975611325299797 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6548649532650000000000 ≤ (3299611975611325299797 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G018082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (3299611975611325299797 : Int) * 8 < (5 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G018082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G018082P06AtanIndex]
theorem q11EdgeS005G018082P06AtanRatio_exact : (q11EdgeS005G018082P06AtanReduced - (q11EdgeS005G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G018082P06AtanReduced * ((q11EdgeS005G018082P06AtanIndex : Rat) / 4)) = q11EdgeS005G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G018082P06AtanReduced = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G018082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G018082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G018082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3299611975611325299797 : Int) * 2 - (1 : Int) * 6548649532650000000000) * (6548649532650000000000 : Int) = (25287209286325299797 : Int) * 6548649532650000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G018082P06AtanReduced - ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (25287209286325299797) (6548649532650000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13097299065300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3299611975611325299797 : Int) * (1 : Int) * (13097299065300000000000 : Int) = (3299611975611325299797 : Int) * 6548649532650000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G018082P06AtanReduced * ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3299611975611325299797) (13097299065300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13097299065300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13097299065300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 13097299065300000000000 + (3299611975611325299797 : Int) * 1) * (13097299065300000000000 : Int) = (16396911040911325299797 : Int) * 1 * 13097299065300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G018082P06AtanReduced * ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16396911040911325299797) (13097299065300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6548649532650000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (13097299065300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16396911040911325299797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16396911040911325299797 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (25287209286325299797 : Int) * 13097299065300000000000 * (16396911040911325299797 : Int) = (50574418572650599594 : Int) * 6548649532650000000000 * (16396911040911325299797 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G018082P06AtanReduced - ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P06AtanReduced * ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (50574418572650599594) (16396911040911325299797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G018082P06AtanRatio = N3.frac (50574418572650599594) (16396911040911325299797) := by simp only [q11EdgeS005G018082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (16396911040911325299797 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (16396911040911325299797 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (50574418572650599594 : Int) * 16396911040911325299797 = (50574418572650599594 : Int) * 16396911040911325299797 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G018082P06AtanReduced - ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G018082P06AtanReduced * ((q11EdgeS005G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G018082P06AtanDown_exact : rdn q11EdgeS005G018082P06AtanRatio = q11EdgeS005G018082P06AtanDown := by
  have hBridge1 : q11EdgeS005G018082P06AtanRatio = N3.frac (50574418572650599594) (16396911040911325299797) := by simp only [q11EdgeS005G018082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16396911040911325299797 : Nat) := by decide +kernel
  have hInt3 : (3391319325 : Int) * 16396911040911325299797 ≤ (50574418572650599594 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (50574418572650599594 : Int) * 1099511627776 < ((3391319325 : Int)+1) * 16396911040911325299797 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G018082P06AtanRatio) = N3.frac (3391319325) 1099511627776 := root129_rdn_cert (3391319325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3391319325 : Int) * 1099511627776 = (3391319325 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G018082P06AtanRatio) = q11EdgeS005G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G018082P06AtanUp_exact : rup q11EdgeS005G018082P06AtanRatio = q11EdgeS005G018082P06AtanUp := by
  have hBridge1 : q11EdgeS005G018082P06AtanRatio = N3.frac (50574418572650599594) (16396911040911325299797) := by simp only [q11EdgeS005G018082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (16396911040911325299797 : Nat) := by decide +kernel
  have hInt3 : ((3391319326 : Int)-1) * 16396911040911325299797 < (50574418572650599594 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (50574418572650599594 : Int) * 1099511627776 ≤ (3391319326 : Int) * 16396911040911325299797 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G018082P06AtanRatio) = N3.frac (3391319326) 1099511627776 := root129_rup_cert (3391319326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G018082P06AtanUp = N3.frac (1695659663) (549755813888) := by simp only [q11EdgeS005G018082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3391319326 : Int) * 549755813888 = (1695659663 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G018082P06AtanRatio) = q11EdgeS005G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G018082P06AtanH0 : Rat := ((198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G018082P06AtanH1 : Rat := ((164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G018082P06AtanH2 : Rat := ((136046299510848892367410215120191782558337656895363675607615688945123225877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G018082P06AtanH3 : Rat := ((16076399055870994877781960644761761874593500637111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G018082P06AtanH4 : Rat := ((13298080506340043855667311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G018082P06AtanP1 : Rat := ((11501046764118455625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G018082P06AtanP2 : Rat := ((132274076670439599061181726735094140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G018082P06AtanP3 : Rat := ((1521290341467315853663356378014128445949501973361572265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G018082P06AtanP4 : Rat := ((17496431359017333408745816733256254128923268422036951882211833081207275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G018082P06AtanP5 : Rat := ((201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G018082P06AtanP6 : Rat := ((2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G018082P06AtanH6_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 6 0 = q11EdgeS005G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G018082P06AtanH5_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 5 1 = q11EdgeS005G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G018082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-11501046764118455625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH6)) = q11EdgeS005G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 5 0 q11EdgeS005G018082P06AtanH6 q11EdgeS005G018082P06AtanH5 q11EdgeS005G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5814d126ef7fbfda : q11EdgeS005G018082P06AtanH4 = N3.frac (13298080506340043855667311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanH4_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 4 2 = q11EdgeS005G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH4 = N3.frac (13298080506340043855667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5814d126ef7fbfda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G018082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11501046764118455625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11501046764118455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH5) = N3.frac (-11501046764118455625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11501046764118455625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298080506340043855667311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH5)) = N3.frac (13298080506340043855667311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298080506340043855667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298080506340043855667311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH5)) = q11EdgeS005G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 4 1 q11EdgeS005G018082P06AtanH5 q11EdgeS005G018082P06AtanH4 q11EdgeS005G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4c021e69d74ef01 : q11EdgeS005G018082P06AtanH3 = N3.frac (16076399055870994877781960644761761874593500637111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanH3_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 3 3 = q11EdgeS005G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH3 = N3.frac (16076399055870994877781960644761761874593500637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c021e69d74ef01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH4 = N3.frac (13298080506340043855667311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5814d126ef7fbfda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11501046764118455625 : Int) * (13298080506340043855667311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16993538419603208367502159621620231679619375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH4) = N3.frac (-16993538419603208367502159621620231679619375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16993538419603208367502159621620231679619375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076399055870994877781960644761761874593500637111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH4)) = N3.frac (16076399055870994877781960644761761874593500637111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076399055870994877781960644761761874593500637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076399055870994877781960644761761874593500637111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH4)) = q11EdgeS005G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 3 2 q11EdgeS005G018082P06AtanH4 q11EdgeS005G018082P06AtanH3 q11EdgeS005G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2a5a6ea1f3b4815 : q11EdgeS005G018082P06AtanH2 = N3.frac (136046299510848892367410215120191782558337656895363675607615688945123225877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanH2_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 2 4 = q11EdgeS005G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH2 = N3.frac (136046299510848892367410215120191782558337656895363675607615688945123225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2a5a6ea1f3b4815
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH3 = N3.frac (16076399055870994877781960644761761874593500637111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4c021e69d74ef01
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11501046764118455625 : Int) * (16076399055870994877781960644761761874593500637111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-184895417340202100738487402588632075720632811796833549597710881699375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH3) = N3.frac (-184895417340202100738487402588632075720632811796833549597710881699375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-184895417340202100738487402588632075720632811796833549597710881699375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136046299510848892367410215120191782558337656895363675607615688945123225877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH3)) = N3.frac (136046299510848892367410215120191782558337656895363675607615688945123225877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136046299510848892367410215120191782558337656895363675607615688945123225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136046299510848892367410215120191782558337656895363675607615688945123225877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH3)) = q11EdgeS005G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 2 3 q11EdgeS005G018082P06AtanH3 q11EdgeS005G018082P06AtanH2 q11EdgeS005G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_115bef0a38aaf8c9 : q11EdgeS005G018082P06AtanH1 = N3.frac (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanH1_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 1 5 = q11EdgeS005G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH1 = N3.frac (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115bef0a38aaf8c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH2 = N3.frac (136046299510848892367410215120191782558337656895363675607615688945123225877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2a5a6ea1f3b4815
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11501046764118455625 : Int) * (136046299510848892367410215120191782558337656895363675607615688945123225877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-312934970551907777178536470698912975703081543555715334811738003378867484349542414890255241625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH2) = N3.frac (-312934970551907777178536470698912975703081543555715334811738003378867484349542414890255241625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-312934970551907777178536470698912975703081543555715334811738003378867484349542414890255241625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH2)) = N3.frac (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH2)) = q11EdgeS005G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 1 4 q11EdgeS005G018082P06AtanH2 q11EdgeS005G018082P06AtanH1 q11EdgeS005G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e18a9ecb3438264 : q11EdgeS005G018082P06AtanH0 = N3.frac (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanH0_exact : hsum (-q11EdgeS005G018082P06AtanDown ^ 2) 0 6 = q11EdgeS005G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge8 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (-11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G018082P06AtanH0 = N3.frac (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e18a9ecb3438264
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G018082P06AtanH1 = N3.frac (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115bef0a38aaf8c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11501046764118455625 : Int) * (164470062960998420621085135765643416085481138976831596139917768588300782282656273724523409928391477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-630525961803983182598358829801545800294385848397354673833722863629693035685781669032336388921127255542076415217569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH1) = N3.frac (-630525961803983182598358829801545800294385848397354673833722863629693035685781669032336388921127255542076415217569375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-630525961803983182598358829801545800294385848397354673833722863629693035685781669032336388921127255542076415217569375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH1)) = N3.frac (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G018082P06AtanDown ^ 2)) * q11EdgeS005G018082P06AtanH1)) = q11EdgeS005G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G018082P06AtanDown ^ 2) 0 5 q11EdgeS005G018082P06AtanH1 q11EdgeS005G018082P06AtanH0 q11EdgeS005G018082P06AtanH1_exact hBridge33
theorem q11EdgeS005G018082P06AtanP0_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f67d24041b922abb : q11EdgeS005G018082P06AtanP1 = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP1_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP1 = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f67d24041b922abb
  have hBridge2 : q11EdgeS005G018082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G018082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP0 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11501046764118455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11501046764118455625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP0 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 0 q11EdgeS005G018082P06AtanP0 q11EdgeS005G018082P06AtanP1 q11EdgeS005G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c956695d4b56423 : q11EdgeS005G018082P06AtanP2 = N3.frac (132274076670439599061181726735094140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP2_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP2 = N3.frac (132274076670439599061181726735094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c956695d4b56423
  have hBridge2 : q11EdgeS005G018082P06AtanP1 = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f67d24041b922abb
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11501046764118455625 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (132274076670439599061181726735094140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP1 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (132274076670439599061181726735094140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132274076670439599061181726735094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (132274076670439599061181726735094140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP1 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 1 q11EdgeS005G018082P06AtanP1 q11EdgeS005G018082P06AtanP2 q11EdgeS005G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cfb55284452da75f : q11EdgeS005G018082P06AtanP3 = N3.frac (1521290341467315853663356378014128445949501973361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP3_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP3 = N3.frac (1521290341467315853663356378014128445949501973361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfb55284452da75f
  have hBridge2 : q11EdgeS005G018082P06AtanP2 = N3.frac (132274076670439599061181726735094140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c956695d4b56423
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132274076670439599061181726735094140625 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1521290341467315853663356378014128445949501973361572265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP2 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (1521290341467315853663356378014128445949501973361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1521290341467315853663356378014128445949501973361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1521290341467315853663356378014128445949501973361572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP2 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 2 q11EdgeS005G018082P06AtanP2 q11EdgeS005G018082P06AtanP3 q11EdgeS005G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d41e28a37bcc9c19 : q11EdgeS005G018082P06AtanP4 = N3.frac (17496431359017333408745816733256254128923268422036951882211833081207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP4_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP4 = N3.frac (17496431359017333408745816733256254128923268422036951882211833081207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d41e28a37bcc9c19
  have hBridge2 : q11EdgeS005G018082P06AtanP3 = N3.frac (1521290341467315853663356378014128445949501973361572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cfb55284452da75f
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1521290341467315853663356378014128445949501973361572265625 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17496431359017333408745816733256254128923268422036951882211833081207275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP3 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (17496431359017333408745816733256254128923268422036951882211833081207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17496431359017333408745816733256254128923268422036951882211833081207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17496431359017333408745816733256254128923268422036951882211833081207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP3 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 3 q11EdgeS005G018082P06AtanP3 q11EdgeS005G018082P06AtanP4 q11EdgeS005G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af76ebb2ca80b1d8 : q11EdgeS005G018082P06AtanP5 = N3.frac (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP5_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP5 = N3.frac (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af76ebb2ca80b1d8
  have hBridge2 : q11EdgeS005G018082P06AtanP4 = N3.frac (17496431359017333408745816733256254128923268422036951882211833081207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d41e28a37bcc9c19
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17496431359017333408745816733256254128923268422036951882211833081207275390625 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP4 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP4 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 4 q11EdgeS005G018082P06AtanP4 q11EdgeS005G018082P06AtanP5 q11EdgeS005G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3557c60ff518c99e : q11EdgeS005G018082P06AtanP6 = N3.frac (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanP6_exact : (q11EdgeS005G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G018082P06AtanP6 = N3.frac (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3557c60ff518c99e
  have hBridge2 : q11EdgeS005G018082P06AtanP5 = N3.frac (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af76ebb2ca80b1d8
  have hBridge3 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3391319325 : Int) * (3391319325 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11501046764118455625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G018082P06AtanDown ^ 2) = (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanDown) := pow_two q11EdgeS005G018082P06AtanDown
  have hBridge10 : (q11EdgeS005G018082P06AtanDown ^ 2) = N3.frac (11501046764118455625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (201227275265246975332467162453320258919487922957571908071311262929429412914634575748443603515625 : Int) * (11501046764118455625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G018082P06AtanP5 * (q11EdgeS005G018082P06AtanDown ^ 2)) = N3.frac (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G018082P06AtanP5 * (q11EdgeS005G018082P06AtanDown ^ 2)) = q11EdgeS005G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G018082P06AtanDown ^ 2) 5 q11EdgeS005G018082P06AtanP5 q11EdgeS005G018082P06AtanP6 q11EdgeS005G018082P06AtanP5_exact hBridge19
def q11EdgeS005G018082P06AtanSeries : QI := ⟨((10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575 : Rat) / (1001 * 2 ^ 520)), ((10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G018082P06AtanShifted : QI := ⟨((764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Rat) / (477313995361328125 * 2 ^ 520)), ((152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G018082P06AtanPositive : QI := ⟨((764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Rat) / (477313995361328125 * 2 ^ 520)), ((152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G018082P06AtanValue : QI := ⟨((-513177245859 : Rat) / 1099511627776), ((-513177245857 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d93f160405d1e50f : q11EdgeS005G018082P06AtanSeries.lo = N3.frac (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2f24805e96a2016 : q11EdgeS005G018082P06AtanSeries.hi = N3.frac (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanSeries_exact : atser q11EdgeS005G018082P06AtanRatio = q11EdgeS005G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G018082P06AtanRatio q11EdgeS005G018082P06AtanDown q11EdgeS005G018082P06AtanUp q11EdgeS005G018082P06AtanH0 q11EdgeS005G018082P06AtanP6 q11EdgeS005G018082P06AtanSeries
    q11EdgeS005G018082P06AtanDown_exact q11EdgeS005G018082P06AtanUp_exact q11EdgeS005G018082P06AtanH0_exact q11EdgeS005G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06AtanDown = N3.frac (3391319325) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082P06AtanUp = N3.frac (1695659663) (549755813888) := by simp only [q11EdgeS005G018082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G018082P06AtanH0 = N3.frac (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e18a9ecb3438264
  have hBridge7 : q11EdgeS005G018082P06AtanP6 = N3.frac (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3557c60ff518c99e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (3391319325 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G018082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (3391319325 : Int) * (198832610086730157420323177885402112777587051662001813133286936730766237202261086204813659866181691893309002165486339420577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (674304873027317908919834140908176820458460395171120117063954789305099862281561955341875472728158885678974657240280670900512082750525 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) = N3.frac (674304873027317908919834140908176820458460395171120117063954789305099862281561955341875472728158885678974657240280670900512082750525) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3391319325 : Int) * (2314324303041742469966851154112388245422003297463733469214750910604297029988122687654336294566769659519195556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) = N3.frac (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat)) = N3.frac (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((674304873027317908919834140908176820458460395171120117063954789305099862281561955341875472728158885678974657240280670900512082750525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) - ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat))) = N3.frac (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((674304873027317908919834140908176820458460395171120117063954789305099862281561955341875472728158885678974657240280670900512082750525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7848612733222617520071814428339895478602482562902482800797277338193699945838824991113089595813178449151118099689483642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10597399426830953880304344273367806051890687197622008303084475984407292028121169627408927336631661665166930092695989752053312763657829612531944131982680166825 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) + ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat))) = N3.frac (10597399426830953880304344273367806051890687197622008303084475984407292028121169627408927336631661665166930092695989752053312763657829612531944131982680166825) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1695659663 : Int) * 1099511627776 - (3391319325 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G018082P06AtanUp - q11EdgeS005G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((10597399426830953880304344273367806051890687197622008303084475984407292028121169627408927336631661665166930092695989752053312763657829612531944131982680166825 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) + ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P06AtanUp - q11EdgeS005G018082P06AtanDown)) = N3.frac (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G018082P06AtanSeries.lo = N3.frac (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93f160405d1e50f
  have hBridge52 : q11EdgeS005G018082P06AtanSeries.hi = N3.frac (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f24805e96a2016
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) - ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat))) = q11EdgeS005G018082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanH0) + ((q11EdgeS005G018082P06AtanDown * q11EdgeS005G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G018082P06AtanUp - q11EdgeS005G018082P06AtanDown)) = q11EdgeS005G018082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e65c92c62987a275 : q11EdgeS005G018082P06AtanShifted.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1524b6f8b2022f81 : q11EdgeS005G018082P06AtanShifted.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanShifted_exact : atanS q11EdgeS005G018082P06AtanReduced = q11EdgeS005G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G018082P06AtanReduced q11EdgeS005G018082P06AtanRatio q11EdgeS005G018082P06AtanIndex q11EdgeS005G018082P06AtanSeries q11EdgeS005G018082P06AtanShifted
    q11EdgeS005G018082P06AtanIndex_exact q11EdgeS005G018082P06AtanRatio_exact q11EdgeS005G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G018082P06AtanSeries.lo = N3.frac (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d93f160405d1e50f
  have hBridge9 : q11EdgeS005G018082P06AtanSeries.hi = N3.frac (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f24805e96a2016
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (10597399426830953880304344273366597365529770914523917243662511640503587245806482645057604555921579835375270913647358336255557534176660340344591951501723135575 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G018082P06AtanSeries.lo) = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (10597399429955824179170652496980784878913646669676355043892112106417308144706166737967512722372088074333485555826976510105840793176173036186911705574276633001 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G018082P06AtanSeries.hi) = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G018082P06AtanShifted.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65c92c62987a275
  have hBridge21 : q11EdgeS005G018082P06AtanShifted.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1524b6f8b2022f81
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G018082P06AtanSeries.lo) = q11EdgeS005G018082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G018082P06AtanSeries.hi) = q11EdgeS005G018082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G018082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a45412b5096424d8 : q11EdgeS005G018082P06AtanPositive.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a35dbc21675290e : q11EdgeS005G018082P06AtanPositive.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G018082P06AtanPositive_exact : atanP q11EdgeS005G018082P06AtanMagnitude = q11EdgeS005G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G018082P06AtanMagnitude q11EdgeS005G018082P06AtanReduced q11EdgeS005G018082P06AtanShifted q11EdgeS005G018082P06AtanPositive
    q11EdgeS005G018082P06AtanReduced_exact q11EdgeS005G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06AtanMagnitude = N3.frac (3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3299611975611325299797 : Int) * 1 ≤ (1 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P06AtanShifted.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65c92c62987a275
  have hBridge10 : q11EdgeS005G018082P06AtanShifted.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1524b6f8b2022f81
  have hBridge11 : q11EdgeS005G018082P06AtanPositive.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a45412b5096424d8
  have hBridge12 : q11EdgeS005G018082P06AtanPositive.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a35dbc21675290e
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G018082P06AtanShifted.lo = q11EdgeS005G018082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G018082P06AtanShifted.hi = q11EdgeS005G018082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G018082P06AtanValue_exact : atanI q11EdgeS005G018082P06AtanArgument = q11EdgeS005G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G018082P06AtanArgument q11EdgeS005G018082P06AtanMagnitude q11EdgeS005G018082P06AtanPositive q11EdgeS005G018082P06AtanValue
    q11EdgeS005G018082P06AtanMagnitude_exact q11EdgeS005G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06AtanArgument = N3.frac (-3299611975611325299797) (6548649532650000000000) := by simp only [q11EdgeS005G018082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6548649532650000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3299611975611325299797 : Int) * 1 < (0 : Int) * 6548649532650000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G018082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G018082P06AtanPositive.lo = N3.frac (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a45412b5096424d8
  have hBridge10 : q11EdgeS005G018082P06AtanPositive.hi = N3.frac (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a35dbc21675290e
  have hBridge11 : (-q11EdgeS005G018082P06AtanPositive.hi) = N3.frac (-152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-513177245859 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 126528924221748394456235704683424648897854579346643122666266538201463818039320453269374756905169801487386860798435710288724643683975235794302495847192847074885380415177097216 rfl
  have hInt14 : (-152932389606246527708776783342342411556221051185707779080861764109005658494869840692638562720090142773774254382657516274555956788119479127489361141450870387604522831065982809 : Int) * 1099511627776 < ((-513177245859 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 201137475628655406732084583969018026239031289462267662761010927744959174980787469674440579336653204643416896282733052819298003696267892050335689764503690525114619584822902783 rfl
  have hBridge15 : (rdn (-q11EdgeS005G018082P06AtanPositive.hi)) = N3.frac (-513177245859) 1099511627776 := root129_rdn_cert (-513177245859 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G018082P06AtanPositive.lo) = N3.frac (-764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-513177245857 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 632644622910107055616908054849254939199671998386865181436005683811064230073392351700664910179402305817981070920780377815508260203771268700132396831443244852845313683481427967 rfl
  have hInt19 : (-764661948029742584269180824397702602254880968368508589968425797839170326405937560885910731743846597861521515795309162937389111226911907477652046286350949763237861642798775107 : Int) * 1099511627776 ≤ (-513177245857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1005687376341911950324693388412958436484757345657688745700381645921050735027147263018411771029712724836037714485063437724604976697444370523058531227039443147154686316518572032 rfl
  have hBridge20 : (rup (-q11EdgeS005G018082P06AtanPositive.lo)) = N3.frac (-513177245857) 1099511627776 := root129_rup_cert (-513177245857 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G018082P06AtanValue.lo = N3.frac (-513177245859) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G018082P06AtanValue.hi = N3.frac (-513177245857) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-513177245859 : Int) * 1099511627776 = (-513177245859 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G018082P06AtanPositive.hi)) = q11EdgeS005G018082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-513177245857 : Int) * 1099511627776 = (-513177245857 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G018082P06AtanPositive.lo)) = q11EdgeS005G018082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G018082P06 : EV := ⟨⟨((-4922147777 : Rat) / 274877906944), ((-19688591105 : Rat) / 1099511627776)⟩, ⟨((120245308105 : Rat) / 1099511627776), ((240490616213 : Rat) / 2199023255552)⟩, ⟨((-513177245859 : Rat) / 1099511627776), ((-513177245857 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G018082P06AtU_exact : edge q11EdgeS005G018082P06U q11EdgeS005G018082Y = q11EdgeS005G018082P06 := by
  refine q11Edge082_exact q11EdgeS005G018082P06U q11EdgeS005G018082Y q11EdgeS005G018082P06LogArgument q11EdgeS005G018082P06AtanArgument q11EdgeS005G018082P06LogValue q11EdgeS005G018082P06AtanValue q11EdgeS005G018082P06
    q11EdgeS005G018082P06LogArgument_exact q11EdgeS005G018082P06AtanArgument_exact q11EdgeS005G018082P06LogValue_exact q11EdgeS005G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G018082P06U = N3.frac (-9898835926833975899391) (19719906039674818205000) := by simp only [q11EdgeS005G018082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G018082Y = N3.frac (3929189719590000000) (3943981207934963641) := by simp only [q11EdgeS005G018082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (19719906039674818205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-9898835926833975899391 : Int) * 1 < (0 : Int) * 19719906039674818205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G018082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3943981207934963641 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3943981207934963641 ≤ (3929189719590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G018082P06LogValue.lo = N3.frac (120245308105) (549755813888) := by simp only [q11EdgeS005G018082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G018082P06LogValue.hi = N3.frac (240490616213) (1099511627776) := by simp only [q11EdgeS005G018082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (120245308105 : Int) * (1099511627776 : Int) = (120245308105 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) = N3.frac (120245308105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (240490616213 : Int) * (2199023255552 : Int) = (240490616213 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) = N3.frac (240490616213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G018082P06AtanValue.lo = N3.frac (-513177245859) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G018082P06AtanValue.hi = N3.frac (-513177245857) (1099511627776) := by simp only [q11EdgeS005G018082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((240490616213 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1958532639339 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1958532639339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-9898835926833975899391 : Int) * (-1958532639339 : Int) * (43364531978545266004592856924160000 : Int) = (19387193254165863112293371552742549 : Int) * 19719906039674818205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (19387193254165863112293371552742549) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (3929189719590000000 : Int) * (-513177245859 : Int) * (33878540608238489066088169472 : Int) = (-15752896552786661708420390625 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.lo) = N3.frac (-15752896552786661708420390625) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (43364531978545266004592856924160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((19387193254165863112293371552742549 : Int) * 33878540608238489066088169472 + (-15752896552786661708420390625 : Int) * 43364531978545266004592856924160000) * (43364531978545266004592856924160000 : Int) = (-776514333401063874484728447257451 : Int) * 43364531978545266004592856924160000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.lo)) = N3.frac (-776514333401063874484728447257451) (43364531978545266004592856924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((120245308105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-979266319671 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-979266319671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19719906039674818205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-9898835926833975899391 : Int) * (-979266319671 : Int) * (21682265989272633002296428462080000 : Int) = (9693596627097779810036936740220361 : Int) * 19719906039674818205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (9693596627097779810036936740220361) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3943981207934963641 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (3929189719590000000 : Int) * (-513177245857 : Int) * (33878540608238489066088169472 : Int) = (-15752896552725268119051796875 : Int) * 3943981207934963641 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.hi) = N3.frac (-15752896552725268119051796875) (33878540608238489066088169472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (33878540608238489066088169472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (21682265989272633002296428462080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9693596627097779810036936740220361 : Int) * 33878540608238489066088169472 + (-15752896552725268119051796875 : Int) * 21682265989272633002296428462080000) * (21682265989272633002296428462080000 : Int) = (-388257166646391786156213259779639 : Int) * 21682265989272633002296428462080000 * 33878540608238489066088169472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.hi)) = N3.frac (-388257166646391786156213259779639) (21682265989272633002296428462080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43364531978545266004592856924160000 : Nat) := by decide +kernel
  have hInt79 : (-19688591108 : Int) * 43364531978545266004592856924160000 ≤ (-776514333401063874484728447257451 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-776514333401063874484728447257451 : Int) * 1099511627776 < ((-19688591108 : Int)+1) * 43364531978545266004592856924160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.lo))) = N3.frac (-19688591108) 1099511627776 := root129_rdn_cert (-19688591108 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21682265989272633002296428462080000 : Nat) := by decide +kernel
  have hInt83 : ((-19688591105 : Int)-1) * 21682265989272633002296428462080000 < (-388257166646391786156213259779639 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-388257166646391786156213259779639 : Int) * 1099511627776 ≤ (-19688591105 : Int) * 21682265989272633002296428462080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.hi))) = N3.frac (-19688591105) 1099511627776 := root129_rup_cert (-19688591105 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G018082P06.g.lo = N3.frac (-4922147777) (274877906944) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-19688591108 : Int) * 274877906944 = (-4922147777 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.lo))) = q11EdgeS005G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G018082P06.g.hi = N3.frac (-19688591105) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-19688591105 : Int) * 1099511627776 = (-19688591105 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G018082Y * q11EdgeS005G018082P06AtanValue.hi))) = q11EdgeS005G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G018082P06.l.lo = N3.frac (120245308105) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (120245308105 : Int) * 1099511627776 = (120245308105 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.lo) = q11EdgeS005G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G018082P06.l.hi = N3.frac (240490616213) (2199023255552) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (240490616213 : Int) * 2199023255552 = (240490616213 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G018082P06LogValue.hi) = q11EdgeS005G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G018082P06.a.lo = N3.frac (-513177245859) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-513177245859 : Int) * 1099511627776 = (-513177245859 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G018082P06AtanValue.lo = q11EdgeS005G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G018082P06.a.hi = N3.frac (-513177245857) (1099511627776) := by simp only [q11EdgeS005G018082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-513177245857 : Int) * 1099511627776 = (-513177245857 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G018082P06AtanValue.hi = q11EdgeS005G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G018082P06_exact : edge (q11EdgeS005G018082X - pinnedEdge 6) q11EdgeS005G018082Y = q11EdgeS005G018082P06 := by
  rw [q11EdgeS005G018082P06U_exact]
  exact q11EdgeS005G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
