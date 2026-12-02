/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G023.Coordinates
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

def q11EdgeS005G023082P06U : Rat := ((-24265315985140461852159 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082P06LogArgument : Rat := ((1302273890399815187548895208455141936772961281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082P06AtanArgument : Rat := ((-8088438661713487284053 : Rat) / 8903609321450000000000)
theorem q11EdgeS005G023082P06U_exact : q11EdgeS005G023082X - pinnedEdge 6 = q11EdgeS005G023082P06U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (32 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-24265315985140461852159 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 6) = N3.frac (-24265315985140461852159) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P06U = N3.frac (-24265315985140461852159) (32210325147922502045000) := by simp only [q11EdgeS005G023082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-24265315985140461852159 : Int) * 32210325147922502045000 = (-24265315985140461852159 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 6) = q11EdgeS005G023082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P06LogArgument_exact : q11EdgeS005G023082P06U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P06LogArgument := by
  have hBridge1 : q11EdgeS005G023082P06U = N3.frac (-24265315985140461852159) (32210325147922502045000) := by simp only [q11EdgeS005G023082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-24265315985140461852159 : Int) * (-24265315985140461852159 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (588805559858713222677972708455141936772961281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06U * q11EdgeS005G023082P06U) = N3.frac (588805559858713222677972708455141936772961281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06U ^ 2) = (q11EdgeS005G023082P06U * q11EdgeS005G023082P06U) := pow_two q11EdgeS005G023082P06U
  have hBridge8 : (q11EdgeS005G023082P06U ^ 2) = N3.frac (588805559858713222677972708455141936772961281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * (5342165592870000000 : Int) * (41500201845395550129851834450121167281 : Int) = (28538733221644078594836900000000000000 : Int) * 6442065029584500409 * 6442065029584500409 := by decide +kernel
  have hBridge14 : (q11EdgeS005G023082Y * q11EdgeS005G023082Y) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G023082Y ^ 2) = (q11EdgeS005G023082Y * q11EdgeS005G023082Y) := pow_two q11EdgeS005G023082Y
  have hBridge16 : (q11EdgeS005G023082Y ^ 2) = N3.frac (28538733221644078594836900000000000000) (41500201845395550129851834450121167281) := hBridge15.trans hBridge14
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41500201845395550129851834450121167281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((588805559858713222677972708455141936772961281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P06U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P06LogArgument = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 = (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P06U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P06AtanArgument_exact : q11EdgeS005G023082P06U / q11EdgeS005G023082Y = q11EdgeS005G023082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P06U = N3.frac (-24265315985140461852159) (32210325147922502045000) := by simp only [q11EdgeS005G023082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-24265315985140461852159 : Int) * 6442065029584500409 * (8903609321450000000000 : Int) = (-8088438661713487284053 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06U / q11EdgeS005G023082Y) = N3.frac (-8088438661713487284053) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P06AtanArgument = N3.frac (-8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-8088438661713487284053 : Int) * 8903609321450000000000 = (-8088438661713487284053 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P06U / q11EdgeS005G023082Y) = q11EdgeS005G023082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P06LogK : Int := 0
def q11EdgeS005G023082P06LogDown : Rat := ((1380104405639 : Rat) / 1099511627776)
def q11EdgeS005G023082P06LogUp : Rat := ((172513050705 : Rat) / 137438953472)
def q11EdgeS005G023082P06LogY : Rat := ((280592777863 : Rat) / 2479616033415)
theorem q11EdgeS005G023082P06LogK_exact : logRed q11EdgeS005G023082P06LogArgument = q11EdgeS005G023082P06LogK := by
  have hBridge1 : q11EdgeS005G023082P06LogArgument = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (475855654475369541171340942847892729898885121 : Int) * 1302273890399815187548895208455141936772961281 + (-597292896772881454631910294102815221541914064 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P06LogArgument.num = (1302273890399815187548895208455141936772961281 : Int) ∧ q11EdgeS005G023082P06LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (475855654475369541171340942847892729898885121) (-597292896772881454631910294102815221541914064) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1302273890399815187548895208455141936772961281 := by decide +kernel
  have hInt6 : (1302273890399815187548895208455141936772961281 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1302273890399815187548895208455141936772961281 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1302273890399815187548895208455141936772961281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P06LogArgument / pow2z (0 : Int)) = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1302273890399815187548895208455141936772961281 : Int) * 3 ≤ (4 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1037505046134888753246295861253029182025000000 ≤ (1302273890399815187548895208455141936772961281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1302273890399815187548895208455141936772961281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G023082P06LogDown_exact : rdn (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK) = q11EdgeS005G023082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogArgument = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1302273890399815187548895208455141936772961281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK) = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (1380104405639 : Int) * 1037505046134888753246295861253029182025000000 ≤ (1302273890399815187548895208455141936772961281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1302273890399815187548895208455141936772961281 : Int) * 1099511627776 < ((1380104405639 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK)) = N3.frac (1380104405639) 1099511627776 := root129_rdn_cert (1380104405639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P06LogDown = N3.frac (1380104405639) (1099511627776) := by simp only [q11EdgeS005G023082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1380104405639 : Int) * 1099511627776 = (1380104405639 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK)) = q11EdgeS005G023082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P06LogUp_exact : rup (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK) = q11EdgeS005G023082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogArgument = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1302273890399815187548895208455141936772961281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (1302273890399815187548895208455141936772961281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK) = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((1380104405640 : Int)-1) * 1037505046134888753246295861253029182025000000 < (1302273890399815187548895208455141936772961281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1302273890399815187548895208455141936772961281 : Int) * 1099511627776 ≤ (1380104405640 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK)) = N3.frac (1380104405640) 1099511627776 := root129_rup_cert (1380104405640 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P06LogUp = N3.frac (172513050705) (137438953472) := by simp only [q11EdgeS005G023082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1380104405640 : Int) * 137438953472 = (172513050705 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P06LogArgument / pow2z q11EdgeS005G023082P06LogK)) = q11EdgeS005G023082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P06LogY_exact : logCoordinate q11EdgeS005G023082P06LogDown = q11EdgeS005G023082P06LogY := by
  have hBridge1 : q11EdgeS005G023082P06LogDown = N3.frac (1380104405639) (1099511627776) := by simp only [q11EdgeS005G023082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1380104405639 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (280592777863 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P06LogDown - (1 : Rat)) = N3.frac (280592777863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1380104405639 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2479616033415 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P06LogDown + (1 : Rat)) = N3.frac (2479616033415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (280592777863 : Int) * 1099511627776 * (2479616033415 : Int) = (280592777863 : Int) * 1099511627776 * (2479616033415 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P06LogDown - (1 : Rat)) / (q11EdgeS005G023082P06LogDown + (1 : Rat))) = N3.frac (280592777863) (2479616033415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P06LogDown = ((q11EdgeS005G023082P06LogDown - (1 : Rat)) / (q11EdgeS005G023082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P06LogDown = N3.frac (280592777863) (2479616033415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (280592777863 : Int) * 2479616033415 = (280592777863 : Int) * 2479616033415 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P06LogDown = q11EdgeS005G023082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P06LogH0 : Rat := ((75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652 : Rat) / 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125)
def q11EdgeS005G023082P06LogH1 : Rat := ((4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383 : Rat) / 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125)
def q11EdgeS005G023082P06LogH2 : Rat := ((401401201120639934659381860755048373186755928010491333232873221931585265632 : Rat) / 1988633865544865470570823039085195265555599211470865009087223462215946203125)
def q11EdgeS005G023082P06LogH3 : Rat := ((46669888794012468845561456282739787268970844366303 : Rat) / 323434214034339078878832151210266837148752096133125)
def q11EdgeS005G023082P06LogH4 : Rat := ((843728927996987606516116 : Rat) / 7514828044984013595798275)
def q11EdgeS005G023082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P06LogP1 : Rat := ((78732306988874862846769 : Rat) / 6148495673168738396562225)
def q11EdgeS005G023082P06LogP2 : Rat := ((6198776163790433572593190408844200758773739361 : Rat) / 37803999042974697531292069621979240705698296950625)
def q11EdgeS005G023082P06LogP3 : Rat := ((488043947882868464696166170240306513981902086273768298138923686974609 : Rat) / 232437724544205055001784511061905940129875232509581624438766378700565140625)
def q11EdgeS005G023082P06LogP4 : Rat := ((38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321 : Rat) / 1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625)
def q11EdgeS005G023082P06LogP5 : Rat := ((3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849 : Rat) / 8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625)
def q11EdgeS005G023082P06LogP6 : Rat := ((238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881 : Rat) / 54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625)
theorem q11EdgeS005G023082P06LogH6_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 6 0 = q11EdgeS005G023082P06LogH6 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P06LogH5_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 5 1 = q11EdgeS005G023082P06LogH5 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6148495673168738396562225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH6)) = q11EdgeS005G023082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 5 0 q11EdgeS005G023082P06LogH6 q11EdgeS005G023082P06LogH5 q11EdgeS005G023082P06LogH6_exact hBridge32
theorem q11EdgeS005G023082P06LogH4_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 4 2 = q11EdgeS005G023082P06LogH4 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH4 = N3.frac (843728927996987606516116) (7514828044984013595798275) := by simp only [q11EdgeS005G023082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67633452404856122362184475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (1 : Int) * (67633452404856122362184475 : Int) = (78732306988874862846769 : Int) * 6148495673168738396562225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH5) = N3.frac (78732306988874862846769) (67633452404856122362184475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67633452404856122362184475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7514828044984013595798275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67633452404856122362184475 + (78732306988874862846769 : Int) * 9) * (7514828044984013595798275 : Int) = (843728927996987606516116 : Int) * 9 * 67633452404856122362184475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH5)) = N3.frac (843728927996987606516116) (7514828044984013595798275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7514828044984013595798275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7514828044984013595798275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (843728927996987606516116 : Int) * 7514828044984013595798275 = (843728927996987606516116 : Int) * 7514828044984013595798275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH5)) = q11EdgeS005G023082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 4 1 q11EdgeS005G023082P06LogH5 q11EdgeS005G023082P06LogH4 q11EdgeS005G023082P06LogH5_exact hBridge32
theorem q11EdgeS005G023082P06LogH3_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 3 3 = q11EdgeS005G023082P06LogH3 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH3 = N3.frac (46669888794012468845561456282739787268970844366303) (323434214034339078878832151210266837148752096133125) := by simp only [q11EdgeS005G023082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH4 = N3.frac (843728927996987606516116) (7514828044984013595798275) := by simp only [q11EdgeS005G023082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7514828044984013595798275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46204887719191296982690307315752405306964585161875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (843728927996987606516116 : Int) * (46204887719191296982690307315752405306964585161875 : Int) = (66428724974453123267306995283911708858037029204 : Int) * 6148495673168738396562225 * 7514828044984013595798275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH4) = N3.frac (66428724974453123267306995283911708858037029204) (46204887719191296982690307315752405306964585161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46204887719191296982690307315752405306964585161875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (323434214034339078878832151210266837148752096133125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46204887719191296982690307315752405306964585161875 + (66428724974453123267306995283911708858037029204 : Int) * 7) * (323434214034339078878832151210266837148752096133125 : Int) = (46669888794012468845561456282739787268970844366303 : Int) * 7 * 46204887719191296982690307315752405306964585161875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH4)) = N3.frac (46669888794012468845561456282739787268970844366303) (323434214034339078878832151210266837148752096133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323434214034339078878832151210266837148752096133125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (323434214034339078878832151210266837148752096133125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46669888794012468845561456282739787268970844366303 : Int) * 323434214034339078878832151210266837148752096133125 = (46669888794012468845561456282739787268970844366303 : Int) * 323434214034339078878832151210266837148752096133125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH4)) = q11EdgeS005G023082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 3 2 q11EdgeS005G023082P06LogH4 q11EdgeS005G023082P06LogH3 q11EdgeS005G023082P06LogH4_exact hBridge32
theorem q11EdgeS005G023082P06LogH2_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 2 4 = q11EdgeS005G023082P06LogH2 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH2 = N3.frac (401401201120639934659381860755048373186755928010491333232873221931585265632) (1988633865544865470570823039085195265555599211470865009087223462215946203125) := by simp only [q11EdgeS005G023082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH3 = N3.frac (46669888794012468845561456282739787268970844366303) (323434214034339078878832151210266837148752096133125) := by simp only [q11EdgeS005G023082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323434214034339078878832151210266837148752096133125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (46669888794012468845561456282739787268970844366303 : Int) * (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) = (3674428011666840545217252938009320075636085716318331415428529488396025007 : Int) * 6148495673168738396562225 * 323434214034339078878832151210266837148752096133125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH3) = N3.frac (3674428011666840545217252938009320075636085716318331415428529488396025007) (1988633865544865470570823039085195265555599211470865009087223462215946203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1988633865544865470570823039085195265555599211470865009087223462215946203125 + (3674428011666840545217252938009320075636085716318331415428529488396025007 : Int) * 5) * (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) = (401401201120639934659381860755048373186755928010491333232873221931585265632 : Int) * 5 * 1988633865544865470570823039085195265555599211470865009087223462215946203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH3)) = N3.frac (401401201120639934659381860755048373186755928010491333232873221931585265632) (1988633865544865470570823039085195265555599211470865009087223462215946203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (401401201120639934659381860755048373186755928010491333232873221931585265632 : Int) * 1988633865544865470570823039085195265555599211470865009087223462215946203125 = (401401201120639934659381860755048373186755928010491333232873221931585265632 : Int) * 1988633865544865470570823039085195265555599211470865009087223462215946203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH3)) = q11EdgeS005G023082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 2 3 q11EdgeS005G023082P06LogH3 q11EdgeS005G023082P06LogH2 q11EdgeS005G023082P06LogH3_exact hBridge32
theorem q11EdgeS005G023082P06LogH1_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 1 5 = q11EdgeS005G023082P06LogH1 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH1 = N3.frac (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383) (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125) := by simp only [q11EdgeS005G023082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH2 = N3.frac (401401201120639934659381860755048373186755928010491333232873221931585265632) (1988633865544865470570823039085195265555599211470865009087223462215946203125) := by simp only [q11EdgeS005G023082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1988633865544865470570823039085195265555599211470865009087223462215946203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (401401201120639934659381860755048373186755928010491333232873221931585265632 : Int) * (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) = (31603242592333323956123612841524270953583657559505299312471225876692739150188485646863866577943008 : Int) * 6148495673168738396562225 * 1988633865544865470570823039085195265555599211470865009087223462215946203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH2) = N3.frac (31603242592333323956123612841524270953583657559505299312471225876692739150188485646863866577943008) (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 + (31603242592333323956123612841524270953583657559505299312471225876692739150188485646863866577943008 : Int) * 3) * (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) = (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383 : Int) * 3 * 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH2)) = N3.frac (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383) (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383 : Int) * 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 = (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383 : Int) * 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH2)) = q11EdgeS005G023082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 1 4 q11EdgeS005G023082P06LogH2 q11EdgeS005G023082P06LogH1 q11EdgeS005G023082P06LogH2_exact hBridge32
theorem q11EdgeS005G023082P06LogH0_exact : hsum (q11EdgeS005G023082P06LogY ^ 2) 0 6 = q11EdgeS005G023082P06LogH0 := by
  have hBridge1 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge8 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P06LogH0 = N3.frac (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652) (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125) := by simp only [q11EdgeS005G023082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P06LogH1 = N3.frac (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383) (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125) := by simp only [q11EdgeS005G023082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (78732306988874862846769 : Int) * (4107305481865475998287188358328157884898733601645220379938922714561337676602452204682518213761927383 : Int) * (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) = (323377636095321252182307425651833044813567751073836592730283553776405277414603140901478552702480281221258905067119634175527 : Int) * 6148495673168738396562225 * 12227106717819428022993194236459900841835449832257145241879354466053934812356791157106963041551953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH1) = N3.frac (323377636095321252182307425651833044813567751073836592730283553776405277414603140901478552702480281221258905067119634175527) (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 + (323377636095321252182307425651833044813567751073836592730283553776405277414603140901478552702480281221258905067119634175527 : Int) * 1) * (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) = (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652 : Int) * 1 * 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH1)) = N3.frac (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652) (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652 : Int) * 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 = (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652 : Int) * 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P06LogY ^ 2) * q11EdgeS005G023082P06LogH1)) = q11EdgeS005G023082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 0 5 q11EdgeS005G023082P06LogH1 q11EdgeS005G023082P06LogH0 q11EdgeS005G023082P06LogH1_exact hBridge32
theorem q11EdgeS005G023082P06LogP0_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P06LogP0 := by
  have hBridge1 : q11EdgeS005G023082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P06LogP1_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P06LogP1 := by
  have hBridge1 : q11EdgeS005G023082P06LogP1 = N3.frac (78732306988874862846769) (6148495673168738396562225) := by simp only [q11EdgeS005G023082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (78732306988874862846769 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 1 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP0 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78732306988874862846769 : Int) * 6148495673168738396562225 = (78732306988874862846769 : Int) * 6148495673168738396562225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP0 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 0 q11EdgeS005G023082P06LogP0 q11EdgeS005G023082P06LogP1 q11EdgeS005G023082P06LogP0_exact hBridge19
theorem q11EdgeS005G023082P06LogP2_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P06LogP2 := by
  have hBridge1 : q11EdgeS005G023082P06LogP2 = N3.frac (6198776163790433572593190408844200758773739361) (37803999042974697531292069621979240705698296950625) := by simp only [q11EdgeS005G023082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP1 = N3.frac (78732306988874862846769) (6148495673168738396562225) := by simp only [q11EdgeS005G023082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37803999042974697531292069621979240705698296950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (78732306988874862846769 : Int) * (78732306988874862846769 : Int) * (37803999042974697531292069621979240705698296950625 : Int) = (6198776163790433572593190408844200758773739361 : Int) * 6148495673168738396562225 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP1 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (6198776163790433572593190408844200758773739361) (37803999042974697531292069621979240705698296950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37803999042974697531292069621979240705698296950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37803999042974697531292069621979240705698296950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6198776163790433572593190408844200758773739361 : Int) * 37803999042974697531292069621979240705698296950625 = (6198776163790433572593190408844200758773739361 : Int) * 37803999042974697531292069621979240705698296950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP1 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 1 q11EdgeS005G023082P06LogP1 q11EdgeS005G023082P06LogP2 q11EdgeS005G023082P06LogP1_exact hBridge19
theorem q11EdgeS005G023082P06LogP3_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P06LogP3 := by
  have hBridge1 : q11EdgeS005G023082P06LogP3 = N3.frac (488043947882868464696166170240306513981902086273768298138923686974609) (232437724544205055001784511061905940129875232509581624438766378700565140625) := by simp only [q11EdgeS005G023082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP2 = N3.frac (6198776163790433572593190408844200758773739361) (37803999042974697531292069621979240705698296950625) := by simp only [q11EdgeS005G023082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (37803999042974697531292069621979240705698296950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (232437724544205055001784511061905940129875232509581624438766378700565140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6198776163790433572593190408844200758773739361 : Int) * (78732306988874862846769 : Int) * (232437724544205055001784511061905940129875232509581624438766378700565140625 : Int) = (488043947882868464696166170240306513981902086273768298138923686974609 : Int) * 37803999042974697531292069621979240705698296950625 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP2 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (488043947882868464696166170240306513981902086273768298138923686974609) (232437724544205055001784511061905940129875232509581624438766378700565140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (232437724544205055001784511061905940129875232509581624438766378700565140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (232437724544205055001784511061905940129875232509581624438766378700565140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (488043947882868464696166170240306513981902086273768298138923686974609 : Int) * 232437724544205055001784511061905940129875232509581624438766378700565140625 = (488043947882868464696166170240306513981902086273768298138923686974609 : Int) * 232437724544205055001784511061905940129875232509581624438766378700565140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP2 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 2 q11EdgeS005G023082P06LogP2 q11EdgeS005G023082P06LogP3 q11EdgeS005G023082P06LogP2_exact hBridge19
theorem q11EdgeS005G023082P06LogP4_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P06LogP4 := by
  have hBridge1 : q11EdgeS005G023082P06LogP4 = N3.frac (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321) (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625) := by simp only [q11EdgeS005G023082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP3 = N3.frac (488043947882868464696166170240306513981902086273768298138923686974609) (232437724544205055001784511061905940129875232509581624438766378700565140625) := by simp only [q11EdgeS005G023082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (232437724544205055001784511061905940129875232509581624438766378700565140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (488043947882868464696166170240306513981902086273768298138923686974609 : Int) * (78732306988874862846769 : Int) * (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 : Int) = (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321 : Int) * 232437724544205055001784511061905940129875232509581624438766378700565140625 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP3 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321) (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321 : Int) * 1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 = (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321 : Int) * 1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP3 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 3 q11EdgeS005G023082P06LogP3 q11EdgeS005G023082P06LogP4 q11EdgeS005G023082P06LogP3_exact hBridge19
theorem q11EdgeS005G023082P06LogP5_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P06LogP5 := by
  have hBridge1 : q11EdgeS005G023082P06LogP5 = N3.frac (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849) (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625) := by simp only [q11EdgeS005G023082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP4 = N3.frac (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321) (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625) := by simp only [q11EdgeS005G023082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38424825928776444146075982837609746500375936178313328021598937967588655850699943874760688321 : Int) * (78732306988874862846769 : Int) * (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 : Int) = (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849 : Int) * 1429142343641231846843360365300507890604143486887198794505379093434875497548196369012502173687890625 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP4 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849) (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849 : Int) * 8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 = (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849 : Int) * 8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP4 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 4 q11EdgeS005G023082P06LogP4 q11EdgeS005G023082P06LogP5 q11EdgeS005G023082P06LogP4_exact hBridge19
theorem q11EdgeS005G023082P06LogP6_exact : (q11EdgeS005G023082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P06LogP6 := by
  have hBridge1 : q11EdgeS005G023082P06LogP6 = N3.frac (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881) (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625) := by simp only [q11EdgeS005G023082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P06LogP5 = N3.frac (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849) (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625) := by simp only [q11EdgeS005G023082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge10 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge9.trans hBridge8
  have hInt11 : (8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3025275191018505676330542440707135073234347714061639776502132935232789392133101926333962318262659947341119990884849 : Int) * (78732306988874862846769 : Int) * (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 : Int) = (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881 : Int) * 8787075516220344262231401730284029976464223625824038718833247060642121327807729266550088362432318384612427728287611806640625 * 6148495673168738396562225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P06LogP5 * (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881) (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881 : Int) * 54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 = (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881 : Int) * 54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P06LogP5 * (q11EdgeS005G023082P06LogY ^ 2)) = q11EdgeS005G023082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06LogY ^ 2) 5 q11EdgeS005G023082P06LogP5 q11EdgeS005G023082P06LogP6 q11EdgeS005G023082P06LogP5_exact hBridge19
def q11EdgeS005G023082P06LogPositive : QI := ⟨((31238918387 : Rat) / 137438953472), ((62477836775 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P06LogPositive_exact : logPos q11EdgeS005G023082P06LogArgument q11EdgeS005G023082P06LogK = q11EdgeS005G023082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P06LogArgument q11EdgeS005G023082P06LogK q11EdgeS005G023082P06LogDown q11EdgeS005G023082P06LogUp q11EdgeS005G023082P06LogY q11EdgeS005G023082P06LogH0 q11EdgeS005G023082P06LogP6 q11EdgeS005G023082P06LogPositive
    q11EdgeS005G023082P06LogDown_exact q11EdgeS005G023082P06LogUp_exact q11EdgeS005G023082P06LogY_exact q11EdgeS005G023082P06LogH0_exact q11EdgeS005G023082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06LogDown = N3.frac (1380104405639) (1099511627776) := by simp only [q11EdgeS005G023082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P06LogUp = N3.frac (172513050705) (137438953472) := by simp only [q11EdgeS005G023082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P06LogY = N3.frac (280592777863) (2479616033415) := by simp only [q11EdgeS005G023082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P06LogH0 = N3.frac (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652) (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125) := by simp only [q11EdgeS005G023082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P06LogP6 = N3.frac (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881) (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625) := by simp only [q11EdgeS005G023082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1380104405639 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2479616033415 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2479616033415 ≤ (280592777863 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G023082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (280592777863 : Int) * (75501690385980488829050966673637422843451925438679501187192508405936776637547397976941123431290093127349807247083353979878652 : Int) * (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) = (21185229038754426031462050872961361406116507938735036104669552291764778197481585105677496243185645444395047434776727097921087572331880676 : Int) * 2479616033415 * 75178312749885167576868659247985589798638357687605664594462224852160371360132794836039644878587612846128548342016234345703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0) = N3.frac (21185229038754426031462050872961361406116507938735036104669552291764778197481585105677496243185645444395047434776727097921087572331880676) (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (21185229038754426031462050872961361406116507938735036104669552291764778197481585105677496243185645444395047434776727097921087572331880676 : Int) * (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) = (42370458077508852062924101745922722812233015877470072209339104583529556394963170211354992486371290888790094869553454195842175144663761352 : Int) * 1 * 186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) = N3.frac (42370458077508852062924101745922722812233015877470072209339104583529556394963170211354992486371290888790094869553454195842175144663761352) (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (133966948886131842080849438982117831623343980582847315703079220598992506410793866533565749495189732081282113336953024283125186274409502764983725854513138427734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (280592777863 : Int) * (238186895065096030163750912938871870449367543869017073975632412879944356597891525048133873256510869793075818957894741093583146327410702881 : Int) * (133966948886131842080849438982117831623343980582847315703079220598992506410793866533565749495189732081282113336953024283125186274409502764983725854513138427734375 : Int) = (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 2479616033415 * 54027295791287745043978357268859784532925372483136902721655133760584788854747326582899865030549384293969081161750923232959493100975328758926025390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) = N3.frac (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303) (133966948886131842080849438982117831623343980582847315703079220598992506410793866533565749495189732081282113336953024283125186274409502764983725854513138427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2479616033415 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (280592777863 : Int) * (280592777863 : Int) * (6148495673168738396562225 : Int) = (78732306988874862846769 : Int) * 2479616033415 * 2479616033415 := by decide +kernel
  have hBridge36 : (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) = N3.frac (78732306988874862846769) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G023082P06LogY ^ 2) = (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogY) := pow_two q11EdgeS005G023082P06LogY
  have hBridge38 : (q11EdgeS005G023082P06LogY ^ 2) = N3.frac (78732306988874862846769) (6148495673168738396562225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6148495673168738396562225 - (78732306988874862846769 : Int) * 1) * (6148495673168738396562225 : Int) = (6069763366179863533715456 : Int) * 1 * 6148495673168738396562225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2)) = N3.frac (6069763366179863533715456) (6148495673168738396562225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (133966948886131842080849438982117831623343980582847315703079220598992506410793866533565749495189732081282113336953024283125186274409502764983725854513138427734375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6148495673168738396562225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (132251484241325483964818763285859871118630539804094422552419220451162001935462174407304128407411858652724864542275842467499301256764830878462401472102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6069763366179863533715456 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 6148495673168738396562225 * (132251484241325483964818763285859871118630539804094422552419220451162001935462174407304128407411858652724864542275842467499301256764830878462401472102400000000000 : Int) = (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 133966948886131842080849438982117831623343980582847315703079220598992506410793866533565749495189732081282113336953024283125186274409502764983725854513138427734375 * (6069763366179863533715456 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))) = N3.frac (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303) (132251484241325483964818763285859871118630539804094422552419220451162001935462174407304128407411858652724864542275842467499301256764830878462401472102400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (132251484241325483964818763285859871118630539804094422552419220451162001935462174407304128407411858652724864542275842467499301256764830878462401472102400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * (66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 : Int) = (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 1 * 132251484241325483964818763285859871118630539804094422552419220451162001935462174407304128407411858652724864542275842467499301256764830878462401472102400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2)))) = N3.frac (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303) (66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G023082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G023082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G023082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((172513050705 : Int) * 1099511627776 - (1380104405639 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1380104405639 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1380104405639 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1380104405639 : Int) = (1 : Int) * 1099511627776 * (1380104405639 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) / q11EdgeS005G023082P06LogDown) = N3.frac (1) (1380104405639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((42370458077508852062924101745922722812233015877470072209339104583529556394963170211354992486371290888790094869553454195842175144663761352 : Int) * 66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 - (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875) * (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Int) = (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973 : Int) * 186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 * 66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) = N3.frac (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973) (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G023082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973 : Int) * 1 + (0 : Int) * 5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000) * (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Int) = (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973 : Int) * 5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogK : Rat) * L2.lo)) = N3.frac (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973) (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((42370458077508852062924101745922722812233015877470072209339104583529556394963170211354992486371290888790094869553454195842175144663761352 : Int) * 66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 + (66833522536878181316500507429120327242818701225681015406198863902164926938672635102001328281349950906293440044369363237807673472167775621457127123303 : Int) * 186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875) * (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) = (231460788823439863443560135229149288788970563693274110235318811909642079485283503824981155483342856610619870366570992895192868050722677600752014020096559149769727 : Int) * 186413349659702580223697631950919285005578933057410729750405326562969734825465849198998619521528635833070969779022369791827470661669921875 * 66125742120662741982409381642929935559315269902047211276209610225581000967731087203652064203705929326362432271137921233749650628382415439231200736051200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) = N3.frac (231460788823439863443560135229149288788970563693274110235318811909642079485283503824981155483342856610619870366570992895192868050722677600752014020096559149769727) (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1380104405639 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((231460788823439863443560135229149288788970563693274110235318811909642079485283503824981155483342856610619870366570992895192868050722677600752014020096559149769727 : Int) * 1380104405639 + (1 : Int) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000) * (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) = (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727 : Int) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 * 1380104405639 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) / q11EdgeS005G023082P06LogDown)) = N3.frac (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727) (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G023082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727 : Int) * 1 + (0 : Int) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000) * (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Int) = (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727 : Int) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) / q11EdgeS005G023082P06LogDown)) + ((q11EdgeS005G023082P06LogK : Rat) * L2.hi)) = N3.frac (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727) (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 : Nat) := by decide +kernel
  have hInt113 : (249911347096 : Int) * 5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 ≤ (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1157303944106906954747121436223005365800768288070976471187839183175655772385484120376350191611006078497771459393285774709131458314991006289046232654778398171859973 : Int) * 1099511627776 < ((249911347096 : Int)+1) * 5091682143291031132645522386505605038067275782457635268268139987369737074515293714681208943685356558129907284877619934998723098385445988820802456675942400000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogK : Rat) * L2.lo))) = N3.frac (249911347096) 1099511627776 := root129_rdn_cert (249911347096 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 : Nat) := by decide +kernel
  have hInt117 : ((249911347100 : Int)-1) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 < (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (231460788824177732567444793691902914823228134207819977218256757138181713772181617961190411195339897435057324592949212596853657690502502837856290106552879149769727 : Int) * 1099511627776 ≤ (249911347100 : Int) * 1018336428658206226529104477301121007613455156491527053653627997473947414903058742936241788737071311625981456975523986999744619677089197764160491335188480000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) / q11EdgeS005G023082P06LogDown)) + ((q11EdgeS005G023082P06LogK : Rat) * L2.hi))) = N3.frac (249911347100) 1099511627776 := root129_rup_cert (249911347100 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G023082P06LogPositive.lo = N3.frac (31238918387) (137438953472) := by simp only [q11EdgeS005G023082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G023082P06LogPositive.hi = N3.frac (62477836775) (274877906944) := by simp only [q11EdgeS005G023082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (249911347096 : Int) * 137438953472 = (31238918387 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogK : Rat) * L2.lo))) = q11EdgeS005G023082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (249911347100 : Int) * 274877906944 = (62477836775 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G023082P06LogY * q11EdgeS005G023082P06LogP6) / ((1 : Rat) - (q11EdgeS005G023082P06LogY ^ 2))))) + ((q11EdgeS005G023082P06LogUp - q11EdgeS005G023082P06LogDown) / q11EdgeS005G023082P06LogDown)) + ((q11EdgeS005G023082P06LogK : Rat) * L2.hi))) = q11EdgeS005G023082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G023082P06LogValue : QI := ⟨((31238918387 : Rat) / 137438953472), ((62477836775 : Rat) / 274877906944)⟩
theorem q11EdgeS005G023082P06LogValue_exact : logI q11EdgeS005G023082P06LogArgument = q11EdgeS005G023082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P06LogArgument q11EdgeS005G023082P06LogK q11EdgeS005G023082P06LogPositive q11EdgeS005G023082P06LogValue q11EdgeS005G023082P06LogK_exact q11EdgeS005G023082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06LogArgument = N3.frac (1302273890399815187548895208455141936772961281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (1302273890399815187548895208455141936772961281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P06LogPositive.lo = N3.frac (31238918387) (137438953472) := by simp only [q11EdgeS005G023082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P06LogPositive.hi = N3.frac (62477836775) (274877906944) := by simp only [q11EdgeS005G023082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P06LogValue.lo = N3.frac (31238918387) (137438953472) := by simp only [q11EdgeS005G023082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P06LogValue.hi = N3.frac (62477836775) (274877906944) := by simp only [q11EdgeS005G023082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (31238918387 : Int) * 137438953472 = (31238918387 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P06LogPositive.lo = q11EdgeS005G023082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62477836775 : Int) * 274877906944 = (62477836775 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P06LogPositive.hi = q11EdgeS005G023082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P06AtanMagnitude : Rat := ((8088438661713487284053 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082P06AtanReduced : Rat := ((8088438661713487284053 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082P06AtanRatio : Rat := ((5642926682503949136212 : Rat) / 59879753270940461852159)
def q11EdgeS005G023082P06AtanDown : Rat := ((12951922735 : Rat) / 137438953472)
def q11EdgeS005G023082P06AtanUp : Rat := ((103615381881 : Rat) / 1099511627776)
def q11EdgeS005G023082P06AtanIndex : Nat := 3
theorem q11EdgeS005G023082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P06AtanArgument = q11EdgeS005G023082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P06AtanArgument = N3.frac (-8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-8088438661713487284053 : Int) * 1 < (0 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P06AtanArgument) = N3.frac (8088438661713487284053) (8903609321450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-8088438661713487284053) (8903609321450000000000))
  have hBridge8 : q11EdgeS005G023082P06AtanMagnitude = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8088438661713487284053 : Int) * 8903609321450000000000 = (8088438661713487284053 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P06AtanArgument) = q11EdgeS005G023082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P06AtanMagnitude = q11EdgeS005G023082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P06AtanMagnitude = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (8088438661713487284053 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P06AtanReduced = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8088438661713487284053 : Int) * 8903609321450000000000 = (8088438661713487284053 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P06AtanMagnitude = q11EdgeS005G023082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P06AtanIndex_exact : atIdx q11EdgeS005G023082P06AtanReduced = q11EdgeS005G023082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P06AtanReduced = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8903609321450000000000 ≤ (8088438661713487284053 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8903609321450000000000 ≤ (8088438661713487284053 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8903609321450000000000 ≤ (8088438661713487284053 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G023082P06AtanIndex]
theorem q11EdgeS005G023082P06AtanRatio_exact : (q11EdgeS005G023082P06AtanReduced - (q11EdgeS005G023082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P06AtanReduced * ((q11EdgeS005G023082P06AtanIndex : Rat) / 4)) = q11EdgeS005G023082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P06AtanReduced = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G023082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G023082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G023082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8088438661713487284053 : Int) * 4 - (3 : Int) * 8903609321450000000000) * (8903609321450000000000 : Int) = (1410731670625987284053 : Int) * 8903609321450000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P06AtanReduced - ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1410731670625987284053) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8088438661713487284053 : Int) * (3 : Int) * (35614437285800000000000 : Int) = (24265315985140461852159 : Int) * 8903609321450000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P06AtanReduced * ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (24265315985140461852159) (35614437285800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 35614437285800000000000 + (24265315985140461852159 : Int) * 1) * (35614437285800000000000 : Int) = (59879753270940461852159 : Int) * 1 * 35614437285800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P06AtanReduced * ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59879753270940461852159) (35614437285800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35614437285800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59879753270940461852159 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59879753270940461852159 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1410731670625987284053 : Int) * 35614437285800000000000 * (59879753270940461852159 : Int) = (5642926682503949136212 : Int) * 8903609321450000000000 * (59879753270940461852159 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P06AtanReduced - ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P06AtanReduced * ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5642926682503949136212) (59879753270940461852159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P06AtanRatio = N3.frac (5642926682503949136212) (59879753270940461852159) := by simp only [q11EdgeS005G023082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (59879753270940461852159 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (59879753270940461852159 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5642926682503949136212 : Int) * 59879753270940461852159 = (5642926682503949136212 : Int) * 59879753270940461852159 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P06AtanReduced - ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P06AtanReduced * ((q11EdgeS005G023082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P06AtanDown_exact : rdn q11EdgeS005G023082P06AtanRatio = q11EdgeS005G023082P06AtanDown := by
  have hBridge1 : q11EdgeS005G023082P06AtanRatio = N3.frac (5642926682503949136212) (59879753270940461852159) := by simp only [q11EdgeS005G023082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59879753270940461852159 : Nat) := by decide +kernel
  have hInt3 : (103615381880 : Int) * 59879753270940461852159 ≤ (5642926682503949136212 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5642926682503949136212 : Int) * 1099511627776 < ((103615381880 : Int)+1) * 59879753270940461852159 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P06AtanRatio) = N3.frac (103615381880) 1099511627776 := root129_rdn_cert (103615381880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103615381880 : Int) * 137438953472 = (12951922735 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P06AtanRatio) = q11EdgeS005G023082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P06AtanUp_exact : rup q11EdgeS005G023082P06AtanRatio = q11EdgeS005G023082P06AtanUp := by
  have hBridge1 : q11EdgeS005G023082P06AtanRatio = N3.frac (5642926682503949136212) (59879753270940461852159) := by simp only [q11EdgeS005G023082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59879753270940461852159 : Nat) := by decide +kernel
  have hInt3 : ((103615381881 : Int)-1) * 59879753270940461852159 < (5642926682503949136212 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5642926682503949136212 : Int) * 1099511627776 ≤ (103615381881 : Int) * 59879753270940461852159 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P06AtanRatio) = N3.frac (103615381881) 1099511627776 := root129_rup_cert (103615381881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P06AtanUp = N3.frac (103615381881) (1099511627776) := by simp only [q11EdgeS005G023082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103615381881 : Int) * 1099511627776 = (103615381881 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P06AtanRatio) = q11EdgeS005G023082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P06AtanH0 : Rat := ((1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G023082P06AtanH1 : Rat := ((29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G023082P06AtanH2 : Rat := ((4641385194990330471506078364779334269427704847087788530223880992117797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G023082P06AtanH3 : Rat := ((35082159408998179563630215107774277512789195519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G023082P06AtanH4 : Rat := ((206274354523463700480599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G023082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P06AtanP1 : Rat := ((167752302533409880225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G023082P06AtanP2 : Rat := ((28140835005260674919102156221648846050625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G023082P06AtanP3 : Rat := ((4720689867345259757340634332846158875364901812623345536390625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G023082P06AtanP4 : Rat := ((791906594793304569801858953359757687209185758131251851711256250573661660062890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G023082P06AtanP5 : Rat := ((132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G023082P06AtanP6 : Rat := ((22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G023082P06AtanH6_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 6 0 = q11EdgeS005G023082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P06AtanH5_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 5 1 = q11EdgeS005G023082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-167752302533409880225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH6)) = q11EdgeS005G023082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 5 0 q11EdgeS005G023082P06AtanH6 q11EdgeS005G023082P06AtanH5 q11EdgeS005G023082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_438f28764a9aed96 : q11EdgeS005G023082P06AtanH4 = N3.frac (206274354523463700480599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanH4_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 4 2 = q11EdgeS005G023082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH4 = N3.frac (206274354523463700480599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_438f28764a9aed96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-167752302533409880225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-167752302533409880225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH5) = N3.frac (-167752302533409880225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-167752302533409880225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206274354523463700480599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH5)) = N3.frac (206274354523463700480599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206274354523463700480599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206274354523463700480599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH5)) = q11EdgeS005G023082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 4 1 q11EdgeS005G023082P06AtanH5 q11EdgeS005G023082P06AtanH4 q11EdgeS005G023082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b80a0b121c396305 : q11EdgeS005G023082P06AtanH3 = N3.frac (35082159408998179563630215107774277512789195519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanH3_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 3 3 = q11EdgeS005G023082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH3 = N3.frac (35082159408998179563630215107774277512789195519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b80a0b121c396305
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH4 = N3.frac (206274354523463700480599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_438f28764a9aed96
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-167752302533409880225 : Int) * (206274354523463700480599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-34602997924903927508908948014389587526254775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH4) = N3.frac (-34602997924903927508908948014389587526254775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-34602997924903927508908948014389587526254775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35082159408998179563630215107774277512789195519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH4)) = N3.frac (35082159408998179563630215107774277512789195519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35082159408998179563630215107774277512789195519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35082159408998179563630215107774277512789195519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH4)) = q11EdgeS005G023082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 3 2 q11EdgeS005G023082P06AtanH4 q11EdgeS005G023082P06AtanH3 q11EdgeS005G023082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dcb6d2b03e3e9755 : q11EdgeS005G023082P06AtanH2 = N3.frac (4641385194990330471506078364779334269427704847087788530223880992117797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanH2_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 2 4 = q11EdgeS005G023082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH2 = N3.frac (4641385194990330471506078364779334269427704847087788530223880992117797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dcb6d2b03e3e9755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH3 = N3.frac (35082159408998179563630215107774277512789195519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b80a0b121c396305
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-167752302533409880225 : Int) * (35082159408998179563630215107774277512789195519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-5885113018703574583996399809363348955986084823473130425463896711775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH3) = N3.frac (-5885113018703574583996399809363348955986084823473130425463896711775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-5885113018703574583996399809363348955986084823473130425463896711775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4641385194990330471506078364779334269427704847087788530223880992117797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH3)) = N3.frac (4641385194990330471506078364779334269427704847087788530223880992117797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4641385194990330471506078364779334269427704847087788530223880992117797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4641385194990330471506078364779334269427704847087788530223880992117797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH3)) = q11EdgeS005G023082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 2 3 q11EdgeS005G023082P06AtanH3 q11EdgeS005G023082P06AtanH2 q11EdgeS005G023082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ecfea1d108e6384d : q11EdgeS005G023082P06AtanH1 = N3.frac (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanH1_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 1 5 = q11EdgeS005G023082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH1 = N3.frac (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecfea1d108e6384d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH2 = N3.frac (4641385194990330471506078364779334269427704847087788530223880992117797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_dcb6d2b03e3e9755
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-167752302533409880225 : Int) * (4641385194990330471506078364779334269427704847087788530223880992117797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-155720610680821505054754099904670816328078852377240888763200366353730690871780453372172865 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH2) = N3.frac (-155720610680821505054754099904670816328078852377240888763200366353730690871780453372172865) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-155720610680821505054754099904670816328078852377240888763200366353730690871780453372172865 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH2)) = N3.frac (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH2)) = q11EdgeS005G023082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 1 4 q11EdgeS005G023082P06AtanH2 q11EdgeS005G023082P06AtanH1 q11EdgeS005G023082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67fee121db8011db : q11EdgeS005G023082P06AtanH0 = N3.frac (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanH0_exact : hsum (-q11EdgeS005G023082P06AtanDown ^ 2) 0 6 = q11EdgeS005G023082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge8 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (-167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P06AtanH0 = N3.frac (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_67fee121db8011db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P06AtanH1 = N3.frac (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ecfea1d108e6384d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-167752302533409880225 : Int) * (29253986297648321365445930526505726383852496081174713729796077371200149324461393242150626751 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-4907423559711328422621720401068229872930482544250419401090983897498122196168848142161077500155221038659590898975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH1) = N3.frac (-4907423559711328422621720401068229872930482544250419401090983897498122196168848142161077500155221038659590898975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-4907423559711328422621720401068229872930482544250419401090983897498122196168848142161077500155221038659590898975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH1)) = N3.frac (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P06AtanDown ^ 2)) * q11EdgeS005G023082P06AtanH1)) = q11EdgeS005G023082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P06AtanDown ^ 2) 0 5 q11EdgeS005G023082P06AtanH1 q11EdgeS005G023082P06AtanH0 q11EdgeS005G023082P06AtanH1_exact hBridge33
theorem q11EdgeS005G023082P06AtanP0_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0f7a5c58ecfb1f5a : q11EdgeS005G023082P06AtanP1 = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP1_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP1 = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f7a5c58ecfb1f5a
  have hBridge2 : q11EdgeS005G023082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP0 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167752302533409880225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (167752302533409880225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP0 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 0 q11EdgeS005G023082P06AtanP0 q11EdgeS005G023082P06AtanP1 q11EdgeS005G023082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_605d0a9ee0fd709b : q11EdgeS005G023082P06AtanP2 = N3.frac (28140835005260674919102156221648846050625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP2_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP2 = N3.frac (28140835005260674919102156221648846050625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_605d0a9ee0fd709b
  have hBridge2 : q11EdgeS005G023082P06AtanP1 = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f7a5c58ecfb1f5a
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167752302533409880225 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (28140835005260674919102156221648846050625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP1 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (28140835005260674919102156221648846050625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28140835005260674919102156221648846050625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (28140835005260674919102156221648846050625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP1 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 1 q11EdgeS005G023082P06AtanP1 q11EdgeS005G023082P06AtanP2 q11EdgeS005G023082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8e1fa25c3c7b2a9e : q11EdgeS005G023082P06AtanP3 = N3.frac (4720689867345259757340634332846158875364901812623345536390625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP3_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP3 = N3.frac (4720689867345259757340634332846158875364901812623345536390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8e1fa25c3c7b2a9e
  have hBridge2 : q11EdgeS005G023082P06AtanP2 = N3.frac (28140835005260674919102156221648846050625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_605d0a9ee0fd709b
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28140835005260674919102156221648846050625 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (4720689867345259757340634332846158875364901812623345536390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP2 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (4720689867345259757340634332846158875364901812623345536390625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4720689867345259757340634332846158875364901812623345536390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (4720689867345259757340634332846158875364901812623345536390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP2 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 2 q11EdgeS005G023082P06AtanP2 q11EdgeS005G023082P06AtanP3 q11EdgeS005G023082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ca41b1f97db72b6b : q11EdgeS005G023082P06AtanP4 = N3.frac (791906594793304569801858953359757687209185758131251851711256250573661660062890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP4_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP4 = N3.frac (791906594793304569801858953359757687209185758131251851711256250573661660062890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ca41b1f97db72b6b
  have hBridge2 : q11EdgeS005G023082P06AtanP3 = N3.frac (4720689867345259757340634332846158875364901812623345536390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8e1fa25c3c7b2a9e
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4720689867345259757340634332846158875364901812623345536390625 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (791906594793304569801858953359757687209185758131251851711256250573661660062890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP3 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (791906594793304569801858953359757687209185758131251851711256250573661660062890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (791906594793304569801858953359757687209185758131251851711256250573661660062890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (791906594793304569801858953359757687209185758131251851711256250573661660062890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP3 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 3 q11EdgeS005G023082P06AtanP3 q11EdgeS005G023082P06AtanP4 q11EdgeS005G023082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cd51c06e74c09441 : q11EdgeS005G023082P06AtanP5 = N3.frac (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP5_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP5 = N3.frac (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd51c06e74c09441
  have hBridge2 : q11EdgeS005G023082P06AtanP4 = N3.frac (791906594793304569801858953359757687209185758131251851711256250573661660062890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ca41b1f97db72b6b
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (791906594793304569801858953359757687209185758131251851711256250573661660062890625 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP4 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP4 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 4 q11EdgeS005G023082P06AtanP4 q11EdgeS005G023082P06AtanP5 q11EdgeS005G023082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_69b650410efcfb84 : q11EdgeS005G023082P06AtanP6 = N3.frac (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanP6_exact : (q11EdgeS005G023082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P06AtanP6 = N3.frac (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_69b650410efcfb84
  have hBridge2 : q11EdgeS005G023082P06AtanP5 = N3.frac (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cd51c06e74c09441
  have hBridge3 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12951922735 : Int) * (12951922735 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (167752302533409880225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P06AtanDown ^ 2) = (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanDown) := pow_two q11EdgeS005G023082P06AtanDown
  have hBridge10 : (q11EdgeS005G023082P06AtanDown ^ 2) = N3.frac (167752302533409880225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132844154667968857649465722515364722485509075741407506030892745396231221947470820751789904248525390625 : Int) * (167752302533409880225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P06AtanP5 * (q11EdgeS005G023082P06AtanDown ^ 2)) = N3.frac (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P06AtanP5 * (q11EdgeS005G023082P06AtanDown ^ 2)) = q11EdgeS005G023082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P06AtanDown ^ 2) 5 q11EdgeS005G023082P06AtanP5 q11EdgeS005G023082P06AtanP6 q11EdgeS005G023082P06AtanP5_exact hBridge19
def q11EdgeS005G023082P06AtanSeries : QI := ⟨((5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965 : Rat) / (9009 * 2 ^ 481)), ((5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G023082P06AtanShifted : QI := ⟨((19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G023082P06AtanPositive : QI := ⟨((19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Rat) / (4295825958251953125 * 2 ^ 481)), ((19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G023082P06AtanValue : QI := ⟨((-3167371995 : Rat) / 4294967296), ((-405423615359 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_46f1c3af872bc37d : q11EdgeS005G023082P06AtanSeries.lo = N3.frac (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7d44d1c4a416b73 : q11EdgeS005G023082P06AtanSeries.hi = N3.frac (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanSeries_exact : atser q11EdgeS005G023082P06AtanRatio = q11EdgeS005G023082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P06AtanRatio q11EdgeS005G023082P06AtanDown q11EdgeS005G023082P06AtanUp q11EdgeS005G023082P06AtanH0 q11EdgeS005G023082P06AtanP6 q11EdgeS005G023082P06AtanSeries
    q11EdgeS005G023082P06AtanDown_exact q11EdgeS005G023082P06AtanUp_exact q11EdgeS005G023082P06AtanH0_exact q11EdgeS005G023082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06AtanDown = N3.frac (12951922735) (137438953472) := by simp only [q11EdgeS005G023082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P06AtanUp = N3.frac (103615381881) (1099511627776) := by simp only [q11EdgeS005G023082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P06AtanH0 = N3.frac (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_67fee121db8011db
  have hBridge7 : q11EdgeS005G023082P06AtanP6 = N3.frac (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_69b650410efcfb84
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (12951922735 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (12951922735 : Int) * (1661693546539249492751046174459742583537729876002658427088665322812846432713960970809870570121624963231298489989857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (21522126424024486074999492642019916309969960311287562602249024255345819861931598849735033999565686076418993976070798797698895 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) = N3.frac (21522126424024486074999492642019916309969960311287562602249024255345819861931598849735033999565686076418993976070798797698895) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12951922735 : Int) * (22284912823656206165040827024877248648699091440699226246135772020172154077586269524347928796944411662363115996152587890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) = N3.frac (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat)) = N3.frac (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((21522126424024486074999492642019916309969960311287562602249024255345819861931598849735033999565686076418993976070798797698895 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) - ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat))) = N3.frac (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((21522126424024486074999492642019916309969960311287562602249024255345819861931598849735033999565686076418993976070798797698895 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (288632469048205862452839449746710047357333790604636212714234611524844601011412558176239575035305523940959985896010875629671630859375 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5285039160174811096996505532139599173999903613029878390259454665976487822930041071689652802062808969873053734481481786676800459915769964037764974715 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) + ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat))) = N3.frac (5285039160174811096996505532139599173999903613029878390259454665976487822930041071689652802062808969873053734481481786676800459915769964037764974715) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((103615381881 : Int) * 137438953472 - (12951922735 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P06AtanUp - q11EdgeS005G023082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((5285039160174811096996505532139599173999903613029878390259454665976487822930041071689652802062808969873053734481481786676800459915769964037764974715 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) + ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P06AtanUp - q11EdgeS005G023082P06AtanDown)) = N3.frac (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P06AtanSeries.lo = N3.frac (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46f1c3af872bc37d
  have hBridge52 : q11EdgeS005G023082P06AtanSeries.hi = N3.frac (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7d44d1c4a416b73
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) - ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat))) = q11EdgeS005G023082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanH0) + ((q11EdgeS005G023082P06AtanDown * q11EdgeS005G023082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P06AtanUp - q11EdgeS005G023082P06AtanDown)) = q11EdgeS005G023082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8cc27f9fa07d4c7a : q11EdgeS005G023082P06AtanShifted.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_696635719a826041 : q11EdgeS005G023082P06AtanShifted.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanShifted_exact : atanS q11EdgeS005G023082P06AtanReduced = q11EdgeS005G023082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P06AtanReduced q11EdgeS005G023082P06AtanRatio q11EdgeS005G023082P06AtanIndex q11EdgeS005G023082P06AtanSeries q11EdgeS005G023082P06AtanShifted
    q11EdgeS005G023082P06AtanIndex_exact q11EdgeS005G023082P06AtanRatio_exact q11EdgeS005G023082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P06AtanSeries.lo = N3.frac (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46f1c3af872bc37d
  have hBridge9 : q11EdgeS005G023082P06AtanSeries.hi = N3.frac (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e7d44d1c4a416b73
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5285039160174411052394404718814239538522554672904241125625676640185665893758467637072650984257176701822054801025299616136348588842147239157393880965 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G023082P06AtanSeries.lo) = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5285039160225968050646342426490840253572271057170440538840955044141143644839559660335071566838165650934618546685676392592041491142357567366453954683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G023082P06AtanSeries.hi) = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082P06AtanShifted.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8cc27f9fa07d4c7a
  have hBridge21 : q11EdgeS005G023082P06AtanShifted.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_696635719a826041
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G023082P06AtanSeries.lo) = q11EdgeS005G023082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G023082P06AtanSeries.hi) = q11EdgeS005G023082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5a6d3ec9481f61cf : q11EdgeS005G023082P06AtanPositive.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc645b3a19392c4f : q11EdgeS005G023082P06AtanPositive.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G023082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P06AtanPositive_exact : atanP q11EdgeS005G023082P06AtanMagnitude = q11EdgeS005G023082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P06AtanMagnitude q11EdgeS005G023082P06AtanReduced q11EdgeS005G023082P06AtanShifted q11EdgeS005G023082P06AtanPositive
    q11EdgeS005G023082P06AtanReduced_exact q11EdgeS005G023082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06AtanMagnitude = N3.frac (8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (8088438661713487284053 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P06AtanShifted.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8cc27f9fa07d4c7a
  have hBridge10 : q11EdgeS005G023082P06AtanShifted.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_696635719a826041
  have hBridge11 : q11EdgeS005G023082P06AtanPositive.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a6d3ec9481f61cf
  have hBridge12 : q11EdgeS005G023082P06AtanPositive.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc645b3a19392c4f
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P06AtanShifted.lo = q11EdgeS005G023082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P06AtanShifted.hi = q11EdgeS005G023082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P06AtanValue_exact : atanI q11EdgeS005G023082P06AtanArgument = q11EdgeS005G023082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P06AtanArgument q11EdgeS005G023082P06AtanMagnitude q11EdgeS005G023082P06AtanPositive q11EdgeS005G023082P06AtanValue
    q11EdgeS005G023082P06AtanMagnitude_exact q11EdgeS005G023082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06AtanArgument = N3.frac (-8088438661713487284053) (8903609321450000000000) := by simp only [q11EdgeS005G023082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-8088438661713487284053 : Int) * 1 < (0 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P06AtanPositive.lo = N3.frac (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5a6d3ec9481f61cf
  have hBridge10 : q11EdgeS005G023082P06AtanPositive.hi = N3.frac (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dc645b3a19392c4f
  have hBridge11 : (-q11EdgeS005G023082P06AtanPositive.hi) = N3.frac (-19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-810847230720 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7125509200230468705778086502348933975986252474876282764537196829281891650522676527424283965220037668073093900975077789534233738438741251441171323683851491919003648 rfl
  have hInt14 : (-19779431437982583777502960153370586402916827679669305634059752776538194575914864257247571731993907409851494392961498377352839111169247331567849289467706793108223927 : Int) * 1099511627776 < ((-810847230720 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19695467714935216959845396624488448577580795280621387502653874728015790153206636819117919635185654592839687645114811990190927635552946678021612676316148508080996351 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P06AtanPositive.hi)) = N3.frac (-810847230720) 1099511627776 := root129_rdn_cert (-810847230720 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P06AtanPositive.lo) = N3.frac (-19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-810847230718 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7335247814066675909040581174446081075296203437510224543157615119242756474179394952913327582085546753712002281059846508286933600240779515663052829701288196971692031 rfl
  have hInt19 : (-19779431437957999484944201716663950802314320086918464167293272976652437510486477419593004714166375840343947290498074278960328380451990865302938469773288164260792393 : Int) * 1099511627776 ≤ (-810847230718 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19485729101099009756582901952391301478270844317987445724033456438054925329549918393628876018320145507200779265030043271438227773750908413799731170298711803028307968 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P06AtanPositive.lo)) = N3.frac (-810847230718) 1099511627776 := root129_rup_cert (-810847230718 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P06AtanValue.lo = N3.frac (-3167371995) (4294967296) := by simp only [q11EdgeS005G023082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P06AtanValue.hi = N3.frac (-405423615359) (549755813888) := by simp only [q11EdgeS005G023082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-810847230720 : Int) * 4294967296 = (-3167371995 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P06AtanPositive.hi)) = q11EdgeS005G023082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-810847230718 : Int) * 549755813888 = (-405423615359 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P06AtanPositive.lo)) = q11EdgeS005G023082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P06 : EV := ⟨⟨((30883067467 : Rat) / 549755813888), ((30883067469 : Rat) / 549755813888)⟩, ⟨((31238918387 : Rat) / 274877906944), ((62477836775 : Rat) / 549755813888)⟩, ⟨((-3167371995 : Rat) / 4294967296), ((-405423615359 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G023082P06AtU_exact : edge q11EdgeS005G023082P06U q11EdgeS005G023082Y = q11EdgeS005G023082P06 := by
  refine q11Edge082_exact q11EdgeS005G023082P06U q11EdgeS005G023082Y q11EdgeS005G023082P06LogArgument q11EdgeS005G023082P06AtanArgument q11EdgeS005G023082P06LogValue q11EdgeS005G023082P06AtanValue q11EdgeS005G023082P06
    q11EdgeS005G023082P06LogArgument_exact q11EdgeS005G023082P06AtanArgument_exact q11EdgeS005G023082P06LogValue_exact q11EdgeS005G023082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P06U = N3.frac (-24265315985140461852159) (32210325147922502045000) := by simp only [q11EdgeS005G023082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-24265315985140461852159 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P06LogValue.lo = N3.frac (31238918387) (137438953472) := by simp only [q11EdgeS005G023082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P06LogValue.hi = N3.frac (62477836775) (274877906944) := by simp only [q11EdgeS005G023082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (31238918387 : Int) * (274877906944 : Int) = (31238918387 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) = N3.frac (31238918387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (62477836775 : Int) * (549755813888 : Int) = (62477836775 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) = N3.frac (62477836775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P06AtanValue.lo = N3.frac (-3167371995) (4294967296) := by simp only [q11EdgeS005G023082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P06AtanValue.hi = N3.frac (-405423615359) (549755813888) := by simp only [q11EdgeS005G023082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((62477836775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487277977113 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) - (1 : Rat)) = N3.frac (-487277977113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-24265315985140461852159 : Int) * (-487277977113 : Int) * (17707813517293249104098319400960000 : Int) = (11823954087246987018486582791636967 : Int) * 32210325147922502045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) - (1 : Rat))) = N3.frac (11823954087246987018486582791636967) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (216159832974771107227762688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-3167371995 : Int) * (216159832974771107227762688 : Int) = (-132192388214914138091015625 : Int) * 6442065029584500409 * 4294967296 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.lo) = N3.frac (-132192388214914138091015625) (216159832974771107227762688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (216159832974771107227762688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (17707813517293249104098319400960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11823954087246987018486582791636967 : Int) * 216159832974771107227762688 + (-132192388214914138091015625 : Int) * 17707813517293249104098319400960000) * (17707813517293249104098319400960000 : Int) = (994753644681220826070582791636967 : Int) * 17707813517293249104098319400960000 * 216159832974771107227762688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.lo)) = N3.frac (994753644681220826070582791636967) (17707813517293249104098319400960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((31238918387 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-243638988557 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) - (1 : Rat)) = N3.frac (-243638988557) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-24265315985140461852159 : Int) * (-243638988557 : Int) * (8853906758646624552049159700480000 : Int) = (5911977043635626167235861626744563 : Int) * 32210325147922502045000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) - (1 : Rat))) = N3.frac (5911977043635626167235861626744563) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-405423615359 : Int) * (27668458620770701725153624064 : Int) = (-16920625691467274006955703125 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.hi) = N3.frac (-16920625691467274006955703125) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8853906758646624552049159700480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5911977043635626167235861626744563 : Int) * 27668458620770701725153624064 + (-16920625691467274006955703125 : Int) * 8853906758646624552049159700480000) * (8853906758646624552049159700480000 : Int) = (497376822366098485010036626744563 : Int) * 8853906758646624552049159700480000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.hi)) = N3.frac (497376822366098485010036626744563) (8853906758646624552049159700480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17707813517293249104098319400960000 : Nat) := by decide +kernel
  have hInt79 : (61766134934 : Int) * 17707813517293249104098319400960000 ≤ (994753644681220826070582791636967 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (994753644681220826070582791636967 : Int) * 1099511627776 < ((61766134934 : Int)+1) * 17707813517293249104098319400960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.lo))) = N3.frac (61766134934) 1099511627776 := root129_rdn_cert (61766134934 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8853906758646624552049159700480000 : Nat) := by decide +kernel
  have hInt83 : ((61766134938 : Int)-1) * 8853906758646624552049159700480000 < (497376822366098485010036626744563 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (497376822366098485010036626744563 : Int) * 1099511627776 ≤ (61766134938 : Int) * 8853906758646624552049159700480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.hi))) = N3.frac (61766134938) 1099511627776 := root129_rup_cert (61766134938 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P06.g.lo = N3.frac (30883067467) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (61766134934 : Int) * 549755813888 = (30883067467 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.lo))) = q11EdgeS005G023082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P06.g.hi = N3.frac (30883067469) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (61766134938 : Int) * 549755813888 = (30883067469 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P06AtanValue.hi))) = q11EdgeS005G023082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P06.l.lo = N3.frac (31238918387) (274877906944) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (31238918387 : Int) * 274877906944 = (31238918387 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.lo) = q11EdgeS005G023082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P06.l.hi = N3.frac (62477836775) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (62477836775 : Int) * 549755813888 = (62477836775 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P06LogValue.hi) = q11EdgeS005G023082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P06.a.lo = N3.frac (-3167371995) (4294967296) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-3167371995 : Int) * 4294967296 = (-3167371995 : Int) * 4294967296 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P06AtanValue.lo = q11EdgeS005G023082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P06.a.hi = N3.frac (-405423615359) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-405423615359 : Int) * 549755813888 = (-405423615359 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P06AtanValue.hi = q11EdgeS005G023082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P06_exact : edge (q11EdgeS005G023082X - pinnedEdge 6) q11EdgeS005G023082Y = q11EdgeS005G023082P06 := by
  rw [q11EdgeS005G023082P06U_exact]
  exact q11EdgeS005G023082P06AtU_exact

end Li2Lean.P0.Q11Data
end
