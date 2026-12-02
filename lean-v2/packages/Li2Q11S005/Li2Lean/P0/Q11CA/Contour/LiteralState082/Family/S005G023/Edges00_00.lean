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

def q11EdgeS005G023082P00U : Rat := ((-107572124198585318409 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082P00LogArgument : Rat := ((713479902303006560735954880990119603914291281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082P00AtanArgument : Rat := ((-35857374732861772803 : Rat) / 8903609321450000000000)
theorem q11EdgeS005G023082P00U_exact : q11EdgeS005G023082X - pinnedEdge 0 = q11EdgeS005G023082P00U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 32 - (8 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (-107572124198585318409 : Int) * 32210325147922502045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X - pinnedEdge 0) = N3.frac (-107572124198585318409) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082P00U = N3.frac (-107572124198585318409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-107572124198585318409 : Int) * 32210325147922502045000 = (-107572124198585318409 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X - pinnedEdge 0) = q11EdgeS005G023082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082P00LogArgument_exact : q11EdgeS005G023082P00U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082P00LogArgument := by
  have hBridge1 : q11EdgeS005G023082P00U = N3.frac (-107572124198585318409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-107572124198585318409 : Int) * (-107572124198585318409 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (11571761904595865032380990119603914291281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00U * q11EdgeS005G023082P00U) = N3.frac (11571761904595865032380990119603914291281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00U ^ 2) = (q11EdgeS005G023082P00U * q11EdgeS005G023082P00U) := pow_two q11EdgeS005G023082P00U
  have hBridge8 : (q11EdgeS005G023082P00U ^ 2) = N3.frac (11571761904595865032380990119603914291281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11571761904595865032380990119603914291281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082P00U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082P00LogArgument = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 = (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082P00U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082P00AtanArgument_exact : q11EdgeS005G023082P00U / q11EdgeS005G023082Y = q11EdgeS005G023082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G023082P00U = N3.frac (-107572124198585318409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-107572124198585318409 : Int) * 6442065029584500409 * (8903609321450000000000 : Int) = (-35857374732861772803 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00U / q11EdgeS005G023082Y) = N3.frac (-35857374732861772803) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082P00AtanArgument = N3.frac (-35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-35857374732861772803 : Int) * 8903609321450000000000 = (-35857374732861772803 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P00U / q11EdgeS005G023082Y) = q11EdgeS005G023082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082P00LogK : Int := 0
def q11EdgeS005G023082P00LogDown : Rat := ((756121092315 : Rat) / 1099511627776)
def q11EdgeS005G023082P00LogUp : Rat := ((189030273079 : Rat) / 274877906944)
def q11EdgeS005G023082P00LogY : Rat := ((-343390535461 : Rat) / 1855632720091)
theorem q11EdgeS005G023082P00LogK_exact : logRed q11EdgeS005G023082P00LogArgument = q11EdgeS005G023082P00LogK := by
  have hBridge1 : q11EdgeS005G023082P00LogArgument = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (315098560764259620224125726877540870261355121 : Int) * 713479902303006560735954880990119603914291281 + (-216689539185791052381839034307765362561869255 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082P00LogArgument.num = (713479902303006560735954880990119603914291281 : Int) ∧ q11EdgeS005G023082P00LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (315098560764259620224125726877540870261355121) (-216689539185791052381839034307765362561869255) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 713479902303006560735954880990119603914291281 := by decide +kernel
  have hInt6 : (713479902303006560735954880990119603914291281 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 713479902303006560735954880990119603914291281 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (518752523067444376623147930626514591012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (713479902303006560735954880990119603914291281 : Int) * 2 * (518752523067444376623147930626514591012500000 : Int) = (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G023082P00LogArgument / pow2z (-1 : Int)) = N3.frac (713479902303006560735954880990119603914291281) (518752523067444376623147930626514591012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (518752523067444376623147930626514591012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 518752523067444376623147930626514591012500000 < (713479902303006560735954880990119603914291281 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G023082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (148 : Int) - 149 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 713479902303006560735954880990119603914291281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G023082P00LogArgument (-1) he hBridge43
theorem q11EdgeS005G023082P00LogDown_exact : rdn (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK) = q11EdgeS005G023082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogArgument = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (713479902303006560735954880990119603914291281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK) = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : (756121092315 : Int) * 1037505046134888753246295861253029182025000000 ≤ (713479902303006560735954880990119603914291281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (713479902303006560735954880990119603914291281 : Int) * 1099511627776 < ((756121092315 : Int)+1) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK)) = N3.frac (756121092315) 1099511627776 := root129_rdn_cert (756121092315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P00LogDown = N3.frac (756121092315) (1099511627776) := by simp only [q11EdgeS005G023082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (756121092315 : Int) * 1099511627776 = (756121092315 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK)) = q11EdgeS005G023082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P00LogUp_exact : rup (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK) = q11EdgeS005G023082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G023082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G023082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogArgument = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (713479902303006560735954880990119603914291281 : Int) * 1 * (1037505046134888753246295861253029182025000000 : Int) = (713479902303006560735954880990119603914291281 : Int) * 1037505046134888753246295861253029182025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK) = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1037505046134888753246295861253029182025000000 : Nat) := by decide +kernel
  have hInt17 : ((756121092316 : Int)-1) * 1037505046134888753246295861253029182025000000 < (713479902303006560735954880990119603914291281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (713479902303006560735954880990119603914291281 : Int) * 1099511627776 ≤ (756121092316 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK)) = N3.frac (756121092316) 1099511627776 := root129_rup_cert (756121092316 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082P00LogUp = N3.frac (189030273079) (274877906944) := by simp only [q11EdgeS005G023082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (756121092316 : Int) * 274877906944 = (189030273079 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082P00LogArgument / pow2z q11EdgeS005G023082P00LogK)) = q11EdgeS005G023082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082P00LogY_exact : logCoordinate q11EdgeS005G023082P00LogDown = q11EdgeS005G023082P00LogY := by
  have hBridge1 : q11EdgeS005G023082P00LogDown = N3.frac (756121092315) (1099511627776) := by simp only [q11EdgeS005G023082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((756121092315 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-343390535461 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082P00LogDown - (1 : Rat)) = N3.frac (-343390535461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((756121092315 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1855632720091 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082P00LogDown + (1 : Rat)) = N3.frac (1855632720091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-343390535461 : Int) * 1099511627776 * (1855632720091 : Int) = (-343390535461 : Int) * 1099511627776 * (1855632720091 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082P00LogDown - (1 : Rat)) / (q11EdgeS005G023082P00LogDown + (1 : Rat))) = N3.frac (-343390535461) (1855632720091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082P00LogDown = ((q11EdgeS005G023082P00LogDown - (1 : Rat)) / (q11EdgeS005G023082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082P00LogDown = N3.frac (-343390535461) (1855632720091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-343390535461 : Int) * 1855632720091 = (-343390535461 : Int) * 1855632720091 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082P00LogDown = q11EdgeS005G023082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082P00LogH0 : Rat := ((1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148 : Rat) / 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465)
def q11EdgeS005G023082P00LogH1 : Rat := ((165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723 : Rat) / 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265)
def q11EdgeS005G023082P00LogH2 : Rat := ((29004434102228836265276798982049740700004430223490874390363524845373773875808 : Rat) / 141467073520834497516043609885324926528383173496004159415795108472287967122065)
def q11EdgeS005G023082P00LogH3 : Rat := ((1205965275934508799378678103217013904014582041836799 : Rat) / 8216773615377973848901012331188673039159327051087973)
def q11EdgeS005G023082P00LogH4 : Rat := ((38938354249193289791873780 : Rat) / 340893906395360031949779819)
def q11EdgeS005G023082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P00LogP1 : Rat := ((117917059844192298482521 : Rat) / 3443372791872323555048281)
def q11EdgeS005G023082P00LogP2 : Rat := ((13904433002298827847678715268679827879342515441 : Rat) / 11856816183806600070564231358136613332120241054961)
def q11EdgeS005G023082P00LogP3 : Rat := ((1639569858431633274252441761521641436402568968330092086406503311106761 : Rat) / 40827438245551081534211720024624798420889804760751561158959627264729572041)
def q11EdgeS005G023082P00LogP4 : Rat := ((193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481 : Rat) / 140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521)
def q11EdgeS005G023082P00LogP5 : Rat := ((22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601 : Rat) / 484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401)
def q11EdgeS005G023082P00LogP6 : Rat := ((2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121 : Rat) / 1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681)
theorem q11EdgeS005G023082P00LogH6_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 6 0 = q11EdgeS005G023082P00LogH6 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082P00LogH5_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 5 1 = q11EdgeS005G023082P00LogH5 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3443372791872323555048281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH6)) = q11EdgeS005G023082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 5 0 q11EdgeS005G023082P00LogH6 q11EdgeS005G023082P00LogH5 q11EdgeS005G023082P00LogH6_exact hBridge32
theorem q11EdgeS005G023082P00LogH4_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 4 2 = q11EdgeS005G023082P00LogH4 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH4 = N3.frac (38938354249193289791873780) (340893906395360031949779819) := by simp only [q11EdgeS005G023082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37877100710595559105531091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (1 : Int) * (37877100710595559105531091 : Int) = (117917059844192298482521 : Int) * 3443372791872323555048281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH5) = N3.frac (117917059844192298482521) (37877100710595559105531091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37877100710595559105531091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (340893906395360031949779819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37877100710595559105531091 + (117917059844192298482521 : Int) * 9) * (340893906395360031949779819 : Int) = (38938354249193289791873780 : Int) * 9 * 37877100710595559105531091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH5)) = N3.frac (38938354249193289791873780) (340893906395360031949779819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340893906395360031949779819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (340893906395360031949779819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38938354249193289791873780 : Int) * 340893906395360031949779819 = (38938354249193289791873780 : Int) * 340893906395360031949779819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH5)) = q11EdgeS005G023082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 4 1 q11EdgeS005G023082P00LogH5 q11EdgeS005G023082P00LogH4 q11EdgeS005G023082P00LogH5_exact hBridge32
theorem q11EdgeS005G023082P00LogH3_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 3 3 = q11EdgeS005G023082P00LogH3 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH3 = N3.frac (1205965275934508799378678103217013904014582041836799) (8216773615377973848901012331188673039159327051087973) := by simp only [q11EdgeS005G023082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH4 = N3.frac (38938354249193289791873780) (340893906395360031949779819) := by simp only [q11EdgeS005G023082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (340893906395360031949779819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1173824802196853406985858904455524719879903864441139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (38938354249193289791873780 : Int) * (1173824802196853406985858904455524719879903864441139 : Int) = (4591496248236484627545599823069883447811168199380 : Int) * 3443372791872323555048281 * 340893906395360031949779819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH4) = N3.frac (4591496248236484627545599823069883447811168199380) (1173824802196853406985858904455524719879903864441139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1173824802196853406985858904455524719879903864441139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8216773615377973848901012331188673039159327051087973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1173824802196853406985858904455524719879903864441139 + (4591496248236484627545599823069883447811168199380 : Int) * 7) * (8216773615377973848901012331188673039159327051087973 : Int) = (1205965275934508799378678103217013904014582041836799 : Int) * 7 * 1173824802196853406985858904455524719879903864441139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH4)) = N3.frac (1205965275934508799378678103217013904014582041836799) (8216773615377973848901012331188673039159327051087973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8216773615377973848901012331188673039159327051087973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8216773615377973848901012331188673039159327051087973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1205965275934508799378678103217013904014582041836799 : Int) * 8216773615377973848901012331188673039159327051087973 = (1205965275934508799378678103217013904014582041836799 : Int) * 8216773615377973848901012331188673039159327051087973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH4)) = q11EdgeS005G023082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 3 2 q11EdgeS005G023082P00LogH4 q11EdgeS005G023082P00LogH3 q11EdgeS005G023082P00LogH4_exact hBridge32
theorem q11EdgeS005G023082P00LogH2_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 2 4 = q11EdgeS005G023082P00LogH2 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH2 = N3.frac (29004434102228836265276798982049740700004430223490874390363524845373773875808) (141467073520834497516043609885324926528383173496004159415795108472287967122065) := by simp only [q11EdgeS005G023082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH3 = N3.frac (1205965275934508799378678103217013904014582041836799) (8216773615377973848901012331188673039159327051087973) := by simp only [q11EdgeS005G023082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8216773615377973848901012331188673039159327051087973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28293414704166899503208721977064985305676634699200831883159021694457593424413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (1205965275934508799378678103217013904014582041836799 : Int) * (28293414704166899503208721977064985305676634699200831883159021694457593424413 : Int) = (142203879612387352413615400996951078865559104858008501440900630183236090279 : Int) * 3443372791872323555048281 * 8216773615377973848901012331188673039159327051087973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH3) = N3.frac (142203879612387352413615400996951078865559104858008501440900630183236090279) (28293414704166899503208721977064985305676634699200831883159021694457593424413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28293414704166899503208721977064985305676634699200831883159021694457593424413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (141467073520834497516043609885324926528383173496004159415795108472287967122065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28293414704166899503208721977064985305676634699200831883159021694457593424413 + (142203879612387352413615400996951078865559104858008501440900630183236090279 : Int) * 5) * (141467073520834497516043609885324926528383173496004159415795108472287967122065 : Int) = (29004434102228836265276798982049740700004430223490874390363524845373773875808 : Int) * 5 * 28293414704166899503208721977064985305676634699200831883159021694457593424413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH3)) = N3.frac (29004434102228836265276798982049740700004430223490874390363524845373773875808) (141467073520834497516043609885324926528383173496004159415795108472287967122065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (141467073520834497516043609885324926528383173496004159415795108472287967122065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (141467073520834497516043609885324926528383173496004159415795108472287967122065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29004434102228836265276798982049740700004430223490874390363524845373773875808 : Int) * 141467073520834497516043609885324926528383173496004159415795108472287967122065 = (29004434102228836265276798982049740700004430223490874390363524845373773875808 : Int) * 141467073520834497516043609885324926528383173496004159415795108472287967122065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH3)) = q11EdgeS005G023082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 2 3 q11EdgeS005G023082P00LogH3 q11EdgeS005G023082P00LogH2 q11EdgeS005G023082P00LogH3_exact hBridge32
theorem q11EdgeS005G023082P00LogH1_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 1 5 = q11EdgeS005G023082P00LogH1 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH1 = N3.frac (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723) (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265) := by simp only [q11EdgeS005G023082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH2 = N3.frac (29004434102228836265276798982049740700004430223490874390363524845373773875808) (141467073520834497516043609885324926528383173496004159415795108472287967122065) := by simp only [q11EdgeS005G023082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (141467073520834497516043609885324926528383173496004159415795108472287967122065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (29004434102228836265276798982049740700004430223490874390363524845373773875808 : Int) * (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) = (3420117591779449608339360712988818057355381372383248114306337300139278467475089817737320871112751968 : Int) * 3443372791872323555048281 * 141467073520834497516043609885324926528383173496004159415795108472287967122065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH2) = N3.frac (3420117591779449608339360712988818057355381372383248114306337300139278467475089817737320871112751968) (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 + (3420117591779449608339360712988818057355381372383248114306337300139278467475089817737320871112751968 : Int) * 3) * (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) = (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723 : Int) * 3 * 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH2)) = N3.frac (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723) (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723 : Int) * 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 = (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723 : Int) * 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH2)) = q11EdgeS005G023082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 1 4 q11EdgeS005G023082P00LogH2 q11EdgeS005G023082P00LogH1 q11EdgeS005G023082P00LogH2_exact hBridge32
theorem q11EdgeS005G023082P00LogH0_exact : hsum (q11EdgeS005G023082P00LogY ^ 2) 0 6 = q11EdgeS005G023082P00LogH0 := by
  have hBridge1 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge8 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082P00LogH0 = N3.frac (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148) (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465) := by simp only [q11EdgeS005G023082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082P00LogH1 = N3.frac (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723) (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265) := by simp only [q11EdgeS005G023082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117917059844192298482521 : Int) * (165794741560927163227296873868002059352915578907916401727342446226907162634052442760806785898344558723 : Int) * (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) = (19550028462492244355610449314601737051282570169636351148853196761265658474955348854674112388480026988173694219620430273580683 : Int) * 3443372791872323555048281 * 487123871907443140856872539465039723886680592606599460839108326780303652499732058829208395081695420265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH1) = N3.frac (19550028462492244355610449314601737051282570169636351148853196761265658474955348854674112388480026988173694219620430273580683) (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 + (19550028462492244355610449314601737051282570169636351148853196761265658474955348854674112388480026988173694219620430273580683 : Int) * 1) * (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) = (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148 : Int) * 1 * 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH1)) = N3.frac (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148) (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148 : Int) * 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 = (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148 : Int) * 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082P00LogY ^ 2) * q11EdgeS005G023082P00LogH1)) = q11EdgeS005G023082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 0 5 q11EdgeS005G023082P00LogH1 q11EdgeS005G023082P00LogH0 q11EdgeS005G023082P00LogH1_exact hBridge32
theorem q11EdgeS005G023082P00LogP0_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P00LogP0 := by
  have hBridge1 : q11EdgeS005G023082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082P00LogP1_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P00LogP1 := by
  have hBridge1 : q11EdgeS005G023082P00LogP1 = N3.frac (117917059844192298482521) (3443372791872323555048281) := by simp only [q11EdgeS005G023082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117917059844192298482521 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP0 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117917059844192298482521 : Int) * 3443372791872323555048281 = (117917059844192298482521 : Int) * 3443372791872323555048281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP0 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 0 q11EdgeS005G023082P00LogP0 q11EdgeS005G023082P00LogP1 q11EdgeS005G023082P00LogP0_exact hBridge19
theorem q11EdgeS005G023082P00LogP2_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P00LogP2 := by
  have hBridge1 : q11EdgeS005G023082P00LogP2 = N3.frac (13904433002298827847678715268679827879342515441) (11856816183806600070564231358136613332120241054961) := by simp only [q11EdgeS005G023082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP1 = N3.frac (117917059844192298482521) (3443372791872323555048281) := by simp only [q11EdgeS005G023082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11856816183806600070564231358136613332120241054961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117917059844192298482521 : Int) * (117917059844192298482521 : Int) * (11856816183806600070564231358136613332120241054961 : Int) = (13904433002298827847678715268679827879342515441 : Int) * 3443372791872323555048281 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP1 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (13904433002298827847678715268679827879342515441) (11856816183806600070564231358136613332120241054961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11856816183806600070564231358136613332120241054961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11856816183806600070564231358136613332120241054961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13904433002298827847678715268679827879342515441 : Int) * 11856816183806600070564231358136613332120241054961 = (13904433002298827847678715268679827879342515441 : Int) * 11856816183806600070564231358136613332120241054961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP1 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 1 q11EdgeS005G023082P00LogP1 q11EdgeS005G023082P00LogP2 q11EdgeS005G023082P00LogP1_exact hBridge19
theorem q11EdgeS005G023082P00LogP3_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P00LogP3 := by
  have hBridge1 : q11EdgeS005G023082P00LogP3 = N3.frac (1639569858431633274252441761521641436402568968330092086406503311106761) (40827438245551081534211720024624798420889804760751561158959627264729572041) := by simp only [q11EdgeS005G023082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP2 = N3.frac (13904433002298827847678715268679827879342515441) (11856816183806600070564231358136613332120241054961) := by simp only [q11EdgeS005G023082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (11856816183806600070564231358136613332120241054961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40827438245551081534211720024624798420889804760751561158959627264729572041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13904433002298827847678715268679827879342515441 : Int) * (117917059844192298482521 : Int) * (40827438245551081534211720024624798420889804760751561158959627264729572041 : Int) = (1639569858431633274252441761521641436402568968330092086406503311106761 : Int) * 11856816183806600070564231358136613332120241054961 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP2 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (1639569858431633274252441761521641436402568968330092086406503311106761) (40827438245551081534211720024624798420889804760751561158959627264729572041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40827438245551081534211720024624798420889804760751561158959627264729572041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40827438245551081534211720024624798420889804760751561158959627264729572041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1639569858431633274252441761521641436402568968330092086406503311106761 : Int) * 40827438245551081534211720024624798420889804760751561158959627264729572041 = (1639569858431633274252441761521641436402568968330092086406503311106761 : Int) * 40827438245551081534211720024624798420889804760751561158959627264729572041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP2 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 2 q11EdgeS005G023082P00LogP2 q11EdgeS005G023082P00LogP3 q11EdgeS005G023082P00LogP2_exact hBridge19
theorem q11EdgeS005G023082P00LogP4_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P00LogP4 := by
  have hBridge1 : q11EdgeS005G023082P00LogP4 = N3.frac (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481) (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521) := by simp only [q11EdgeS005G023082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP3 = N3.frac (1639569858431633274252441761521641436402568968330092086406503311106761) (40827438245551081534211720024624798420889804760751561158959627264729572041) := by simp only [q11EdgeS005G023082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (40827438245551081534211720024624798420889804760751561158959627264729572041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1639569858431633274252441761521641436402568968330092086406503311106761 : Int) * (117917059844192298482521 : Int) * (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 : Int) = (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481 : Int) * 40827438245551081534211720024624798420889804760751561158959627264729572041 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP3 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481) (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481 : Int) * 140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 = (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481 : Int) * 140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP3 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 3 q11EdgeS005G023082P00LogP3 q11EdgeS005G023082P00LogP4 q11EdgeS005G023082P00LogP3_exact hBridge19
theorem q11EdgeS005G023082P00LogP5_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P00LogP5 := by
  have hBridge1 : q11EdgeS005G023082P00LogP5 = N3.frac (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601) (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401) := by simp only [q11EdgeS005G023082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP4 = N3.frac (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481) (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521) := by simp only [q11EdgeS005G023082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (193333257115416795578450413432134484928811384930038098040702391062196248108676876105323424481 : Int) * (117917059844192298482521 : Int) * (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 : Int) = (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601 : Int) * 140584090016578107029400444290054754368450387476652081050247713356508990620413292591402134222711521 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP4 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601) (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601 : Int) * 484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 = (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601 : Int) * 484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP4 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 4 q11EdgeS005G023082P00LogP4 q11EdgeS005G023082P00LogP5 q11EdgeS005G023082P00LogP4_exact hBridge19
theorem q11EdgeS005G023082P00LogP6_exact : (q11EdgeS005G023082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P00LogP6 := by
  have hBridge1 : q11EdgeS005G023082P00LogP6 = N3.frac (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121) (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681) := by simp only [q11EdgeS005G023082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082P00LogP5 = N3.frac (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601) (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401) := by simp only [q11EdgeS005G023082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge10 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge9.trans hBridge8
  have hInt11 : (484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22797289249151218791190988973007715968918412693453626533899717728678829807397359667211194071069268060061611441996601 : Int) * (117917059844192298482521 : Int) * (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 : Int) = (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121 : Int) * 484083430533214605857812290620833345759676950396617479102373455979430799120163255819982179060546031992973473180583889945401 * 3443372791872323555048281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082P00LogP5 * (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121) (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121 : Int) * 1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 = (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121 : Int) * 1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082P00LogP5 * (q11EdgeS005G023082P00LogY ^ 2)) = q11EdgeS005G023082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00LogY ^ 2) 5 q11EdgeS005G023082P00LogP5 q11EdgeS005G023082P00LogP6 q11EdgeS005G023082P00LogP5_exact hBridge19
def q11EdgeS005G023082P00LogPositive : QI := ⟨((-411678976161 : Rat) / 1099511627776), ((-25729935925 : Rat) / 68719476736)⟩
theorem q11EdgeS005G023082P00LogPositive_exact : logPos q11EdgeS005G023082P00LogArgument q11EdgeS005G023082P00LogK = q11EdgeS005G023082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082P00LogArgument q11EdgeS005G023082P00LogK q11EdgeS005G023082P00LogDown q11EdgeS005G023082P00LogUp q11EdgeS005G023082P00LogY q11EdgeS005G023082P00LogH0 q11EdgeS005G023082P00LogP6 q11EdgeS005G023082P00LogPositive
    q11EdgeS005G023082P00LogDown_exact q11EdgeS005G023082P00LogUp_exact q11EdgeS005G023082P00LogY_exact q11EdgeS005G023082P00LogH0_exact q11EdgeS005G023082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00LogDown = N3.frac (756121092315) (1099511627776) := by simp only [q11EdgeS005G023082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P00LogUp = N3.frac (189030273079) (274877906944) := by simp only [q11EdgeS005G023082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P00LogY = N3.frac (-343390535461) (1855632720091) := by simp only [q11EdgeS005G023082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082P00LogH0 = N3.frac (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148) (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465) := by simp only [q11EdgeS005G023082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082P00LogP6 = N3.frac (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121) (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681) := by simp only [q11EdgeS005G023082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (756121092315 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1855632720091 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-343390535461 : Int) * 1 < (0 : Int) * 1855632720091 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082P00LogY) = N3.frac (343390535461) (1855632720091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-343390535461) (1855632720091))
  have hInt18 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-343390535461 : Int) * (1696899115260080853652930036315789280108563203293915916238577221729993377426321030270912362833272027843826778790343608934395148 : Int) * (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) = (-582699095812456320614033623022049056585323234590459185440675457194660150638408248660013786166321996707964978852146889728161133491880343228 : Int) * 1855632720091 * 1677349086797588609297319587001187543057280633124279565089724024968727718951365681416238250444792000855653084570723178660814465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0) = N3.frac (-582699095812456320614033623022049056585323234590459185440675457194660150638408248660013786166321996707964978852146889728161133491880343228) (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-582699095812456320614033623022049056585323234590459185440675457194660150638408248660013786166321996707964978852146889728161133491880343228 : Int) * (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) = (-1165398191624912641228067246044098113170646469180918370881350914389320301276816497320027572332643993415929957704293779456322266983760686456 : Int) * 1 * 3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) = N3.frac (-1165398191624912641228067246044098113170646469180918370881350914389320301276816497320027572332643993415929957704293779456322266983760686456) (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3093116537187037412279473628683958658607121481738791268560753610265615055428864149488091715825444787075001285334289634483937730669155910487686784751059292736971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (343390535461 : Int) * (2688189320677525976534609273624498631722505541537507696999286466840482506138380633540274830829439633087453875208816356327652120982739911121 : Int) * (3093116537187037412279473628683958658607121481738791268560753610265615055428864149488091715825444787075001285334289634483937730669155910487686784751059292736971 : Int) = (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 1855632720091 * 1666879713694287174637281398978546816796846372384659313764282844028027979923911668961633611391556044796606995191267374247169127095723727011008905681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) = N3.frac (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781) (3093116537187037412279473628683958658607121481738791268560753610265615055428864149488091715825444787075001285334289634483937730669155910487686784751059292736971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1855632720091 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-343390535461 : Int) * (-343390535461 : Int) * (3443372791872323555048281 : Int) = (117917059844192298482521 : Int) * 1855632720091 * 1855632720091 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) = N3.frac (117917059844192298482521) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082P00LogY ^ 2) = (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogY) := pow_two q11EdgeS005G023082P00LogY
  have hBridge39 : (q11EdgeS005G023082P00LogY ^ 2) = N3.frac (117917059844192298482521) (3443372791872323555048281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3443372791872323555048281 - (117917059844192298482521 : Int) * 1) * (3443372791872323555048281 : Int) = (3325455732028131256565760 : Int) * 1 * 3443372791872323555048281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2)) = N3.frac (3325455732028131256565760) (3443372791872323555048281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3093116537187037412279473628683958658607121481738791268560753610265615055428864149488091715825444787075001285334289634483937730669155910487686784751059292736971 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3443372791872323555048281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2987193876509271165836892193895971100037719340152581053990007241248585643196555015474702345343647458034609240423586975968787632031815896092828268285212659548160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3325455732028131256565760 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 3443372791872323555048281 * (2987193876509271165836892193895971100037719340152581053990007241248585643196555015474702345343647458034609240423586975968787632031815896092828268285212659548160 : Int) = (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 3093116537187037412279473628683958658607121481738791268560753610265615055428864149488091715825444787075001285334289634483937730669155910487686784751059292736971 * (3325455732028131256565760 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))) = N3.frac (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781) (2987193876509271165836892193895971100037719340152581053990007241248585643196555015474702345343647458034609240423586975968787632031815896092828268285212659548160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2987193876509271165836892193895971100037719340152581053990007241248585643196555015474702345343647458034609240423586975968787632031815896092828268285212659548160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * (1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 : Int) = (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 1 * 2987193876509271165836892193895971100037719340152581053990007241248585643196555015474702345343647458034609240423586975968787632031815896092828268285212659548160 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2)))) = N3.frac (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781) (1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G023082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G023082P00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((189030273079 : Int) * 1099511627776 - (756121092315 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (756121092315 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (756121092315 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (756121092315 : Int) = (1 : Int) * 1099511627776 * (756121092315 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) / q11EdgeS005G023082P00LogDown) = N3.frac (1) (756121092315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1165398191624912641228067246044098113170646469180918370881350914389320301276816497320027572332643993415929957704293779456322266983760686456 : Int) * 1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 - (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315) * (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) = (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963 : Int) * 3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 * 1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) = N3.frac (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963) (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963 : Int) * 1 + (0 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) * (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) = (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogK : Rat) * L2.lo)) = N3.frac (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963) (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1165398191624912641228067246044098113170646469180918370881350914389320301276816497320027572332643993415929957704293779456322266983760686456 : Int) * 1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 + (923098770247997484390956399668332849394853018673104545287993922783284108654461745114827390267622466368476158849094921787367437385195411618735738761781 : Int) * 3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315) * (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) = (-129182669667906992482746211006373534516567906173651476602810842090792373209505020437858184685579549171795925689442801163799603729126652526272838958544108169540141 : Int) * 3112543848476364207409982997382346366170606843465941525022171076925233018329272469545641913849788271172493932776225515081348912361428916315 * 1493596938254635582918446096947985550018859670076290526995003620624292821598277507737351172671823729017304620211793487984393816015907948046414134142606329774080 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) = N3.frac (-129182669667906992482746211006373534516567906173651476602810842090792373209505020437858184685579549171795925689442801163799603729126652526272838958544108169540141) (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (756121092315 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-129182669667906992482746211006373534516567906173651476602810842090792373209505020437858184685579549171795925689442801163799603729126652526272838958544108169540141 : Int) * 756121092315 + (1 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) * (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) = (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 * 756121092315 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) / q11EdgeS005G023082P00LogDown)) = N3.frac (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749) (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749 : Int) * 1 + (0 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) * (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Int) = (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) / q11EdgeS005G023082P00LogDown)) + ((q11EdgeS005G023082P00LogK : Rat) * L2.hi)) = N3.frac (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749) (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Nat) := by decide +kernel
  have hInt114 : (-411678976161 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 ≤ (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-129182670094378624337321048794995391163337682594073571229785142013845565535382278636219510928629803475437505151678786552081457594890408598233119126400019477482963 : Int) * 1099511627776 < ((-411678976161 : Int)+1) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogK : Rat) * L2.lo))) = N3.frac (-411678976161) 1099511627776 := root129_rdn_cert (-411678976161 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 : Nat) := by decide +kernel
  have hInt118 : ((-411678974800 : Int)-1) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 < (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-129182669667450688728964554645419991251708659880302878940119513744686565322134405788654008683320888888086086668004158270452367511147938128981062708435465325064749 : Int) * 1099511627776 ≤ (-411678974800 : Int) * 345020892736820819654161048394984662054356583787623111735845836364211641789202104287328120887191281402997367268924295724394971499674735998721664986942062177812480 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) / q11EdgeS005G023082P00LogDown)) + ((q11EdgeS005G023082P00LogK : Rat) * L2.hi))) = N3.frac (-411678974800) 1099511627776 := root129_rup_cert (-411678974800 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082P00LogPositive.lo = N3.frac (-411678976161) (1099511627776) := by simp only [q11EdgeS005G023082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082P00LogPositive.hi = N3.frac (-25729935925) (68719476736) := by simp only [q11EdgeS005G023082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-411678976161 : Int) * 1099511627776 = (-411678976161 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogK : Rat) * L2.lo))) = q11EdgeS005G023082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-411678974800 : Int) * 68719476736 = (-25729935925 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082P00LogY * q11EdgeS005G023082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082P00LogY) * q11EdgeS005G023082P00LogP6) / ((1 : Rat) - (q11EdgeS005G023082P00LogY ^ 2))))) + ((q11EdgeS005G023082P00LogUp - q11EdgeS005G023082P00LogDown) / q11EdgeS005G023082P00LogDown)) + ((q11EdgeS005G023082P00LogK : Rat) * L2.hi))) = q11EdgeS005G023082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082P00LogValue : QI := ⟨((-411678976161 : Rat) / 1099511627776), ((-25729935925 : Rat) / 68719476736)⟩
theorem q11EdgeS005G023082P00LogValue_exact : logI q11EdgeS005G023082P00LogArgument = q11EdgeS005G023082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082P00LogArgument q11EdgeS005G023082P00LogK q11EdgeS005G023082P00LogPositive q11EdgeS005G023082P00LogValue q11EdgeS005G023082P00LogK_exact q11EdgeS005G023082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00LogArgument = N3.frac (713479902303006560735954880990119603914291281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (713479902303006560735954880990119603914291281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P00LogPositive.lo = N3.frac (-411678976161) (1099511627776) := by simp only [q11EdgeS005G023082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082P00LogPositive.hi = N3.frac (-25729935925) (68719476736) := by simp only [q11EdgeS005G023082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082P00LogValue.lo = N3.frac (-411678976161) (1099511627776) := by simp only [q11EdgeS005G023082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082P00LogValue.hi = N3.frac (-25729935925) (68719476736) := by simp only [q11EdgeS005G023082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-411678976161 : Int) * 1099511627776 = (-411678976161 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082P00LogPositive.lo = q11EdgeS005G023082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-25729935925 : Int) * 68719476736 = (-25729935925 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082P00LogPositive.hi = q11EdgeS005G023082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082P00AtanMagnitude : Rat := ((35857374732861772803 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082P00AtanReduced : Rat := ((35857374732861772803 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082P00AtanRatio : Rat := ((35857374732861772803 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082P00AtanDown : Rat := ((2214023495 : Rat) / 549755813888)
def q11EdgeS005G023082P00AtanUp : Rat := ((4428046991 : Rat) / 1099511627776)
def q11EdgeS005G023082P00AtanIndex : Nat := 0
theorem q11EdgeS005G023082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082P00AtanArgument = q11EdgeS005G023082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082P00AtanArgument = N3.frac (-35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-35857374732861772803 : Int) * 1 < (0 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G023082P00AtanArgument) = N3.frac (35857374732861772803) (8903609321450000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-35857374732861772803) (8903609321450000000000))
  have hBridge8 : q11EdgeS005G023082P00AtanMagnitude = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (35857374732861772803 : Int) * 8903609321450000000000 = (35857374732861772803 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G023082P00AtanArgument) = q11EdgeS005G023082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G023082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082P00AtanMagnitude = q11EdgeS005G023082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G023082P00AtanMagnitude = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (35857374732861772803 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G023082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082P00AtanReduced = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35857374732861772803 : Int) * 8903609321450000000000 = (35857374732861772803 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082P00AtanMagnitude = q11EdgeS005G023082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082P00AtanIndex_exact : atIdx q11EdgeS005G023082P00AtanReduced = q11EdgeS005G023082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G023082P00AtanReduced = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (35857374732861772803 : Int) * 8 < (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G023082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G023082P00AtanIndex]
theorem q11EdgeS005G023082P00AtanRatio_exact : (q11EdgeS005G023082P00AtanReduced - (q11EdgeS005G023082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082P00AtanReduced * ((q11EdgeS005G023082P00AtanIndex : Rat) / 4)) = q11EdgeS005G023082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G023082P00AtanReduced = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G023082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G023082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G023082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((35857374732861772803 : Int) * 1 - (0 : Int) * 8903609321450000000000) * (8903609321450000000000 : Int) = (35857374732861772803 : Int) * 8903609321450000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082P00AtanReduced - ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (35857374732861772803) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35857374732861772803 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8903609321450000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082P00AtanReduced * ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082P00AtanReduced * ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (35857374732861772803 : Int) * 1 * (8903609321450000000000 : Int) = (35857374732861772803 : Int) * 8903609321450000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082P00AtanReduced - ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P00AtanReduced * ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35857374732861772803) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082P00AtanRatio = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (35857374732861772803 : Int) * 8903609321450000000000 = (35857374732861772803 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082P00AtanReduced - ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082P00AtanReduced * ((q11EdgeS005G023082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082P00AtanDown_exact : rdn q11EdgeS005G023082P00AtanRatio = q11EdgeS005G023082P00AtanDown := by
  have hBridge1 : q11EdgeS005G023082P00AtanRatio = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8903609321450000000000 : Nat) := by decide +kernel
  have hInt3 : (4428046990 : Int) * 8903609321450000000000 ≤ (35857374732861772803 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (35857374732861772803 : Int) * 1099511627776 < ((4428046990 : Int)+1) * 8903609321450000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082P00AtanRatio) = N3.frac (4428046990) 1099511627776 := root129_rdn_cert (4428046990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4428046990 : Int) * 549755813888 = (2214023495 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082P00AtanRatio) = q11EdgeS005G023082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082P00AtanUp_exact : rup q11EdgeS005G023082P00AtanRatio = q11EdgeS005G023082P00AtanUp := by
  have hBridge1 : q11EdgeS005G023082P00AtanRatio = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8903609321450000000000 : Nat) := by decide +kernel
  have hInt3 : ((4428046991 : Int)-1) * 8903609321450000000000 < (35857374732861772803 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (35857374732861772803 : Int) * 1099511627776 ≤ (4428046991 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082P00AtanRatio) = N3.frac (4428046991) 1099511627776 := root129_rup_cert (4428046991 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082P00AtanUp = N3.frac (4428046991) (1099511627776) := by simp only [q11EdgeS005G023082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4428046991 : Int) * 1099511627776 = (4428046991 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082P00AtanRatio) = q11EdgeS005G023082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082P00AtanH0 : Rat := ((1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G023082P00AtanH1 : Rat := ((1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G023082P00AtanH2 : Rat := ((19131419235674981391127819880910472255395509315837594976900242983489743637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G023082P00AtanH3 : Rat := ((9042927306353520740069501446255524100376513231839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G023082P00AtanH4 : Rat := ((3324501886839902522306759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G023082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082P00AtanP1 : Rat := ((4901900036412015025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G023082P00AtanP2 : Rat := ((24028623966976114227929838180825750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G023082P00AtanP3 : Rat := ((117785912698650831249498648862087289474733398664403140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G023082P00AtanP4 : Rat := ((577374769746338932618529791542550010359717184128554625067249589094687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G023082P00AtanP5 : Rat := ((2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G023082P00AtanP6 : Rat := ((13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G023082P00AtanH6_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 6 0 = q11EdgeS005G023082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082P00AtanH5_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 5 1 = q11EdgeS005G023082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4901900036412015025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH6)) = q11EdgeS005G023082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 5 0 q11EdgeS005G023082P00AtanH6 q11EdgeS005G023082P00AtanH5 q11EdgeS005G023082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da6cf5daab074109 : q11EdgeS005G023082P00AtanH4 = N3.frac (3324501886839902522306759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanH4_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 4 2 = q11EdgeS005G023082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH4 = N3.frac (3324501886839902522306759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da6cf5daab074109
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4901900036412015025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4901900036412015025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH5) = N3.frac (-4901900036412015025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4901900036412015025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324501886839902522306759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH5)) = N3.frac (3324501886839902522306759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324501886839902522306759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324501886839902522306759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH5)) = q11EdgeS005G023082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 4 1 q11EdgeS005G023082P00AtanH5 q11EdgeS005G023082P00AtanH4 q11EdgeS005G023082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_beffcfbe2591b3b7 : q11EdgeS005G023082P00AtanH3 = N3.frac (9042927306353520740069501446255524100376513231839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanH3_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 3 3 = q11EdgeS005G023082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH3 = N3.frac (9042927306353520740069501446255524100376513231839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beffcfbe2591b3b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH4 = N3.frac (3324501886839902522306759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da6cf5daab074109
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4901900036412015025 : Int) * (3324501886839902522306759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-16296375920152330828350882353869106367053975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH4) = N3.frac (-16296375920152330828350882353869106367053975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-16296375920152330828350882353869106367053975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042927306353520740069501446255524100376513231839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH4)) = N3.frac (9042927306353520740069501446255524100376513231839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042927306353520740069501446255524100376513231839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042927306353520740069501446255524100376513231839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH4)) = q11EdgeS005G023082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 3 2 q11EdgeS005G023082P00AtanH4 q11EdgeS005G023082P00AtanH3 q11EdgeS005G023082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8a600d906ccb2d1e : q11EdgeS005G023082P00AtanH2 = N3.frac (19131419235674981391127819880910472255395509315837594976900242983489743637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanH2_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 2 4 = q11EdgeS005G023082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH2 = N3.frac (19131419235674981391127819880910472255395509315837594976900242983489743637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a600d906ccb2d1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH3 = N3.frac (9042927306353520740069501446255524100376513231839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beffcfbe2591b3b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4901900036412015025 : Int) * (9042927306353520740069501446255524100376513231839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-44327525692285528264673864288459759792951003743310802054832976380975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH3) = N3.frac (-44327525692285528264673864288459759792951003743310802054832976380975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-44327525692285528264673864288459759792951003743310802054832976380975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131419235674981391127819880910472255395509315837594976900242983489743637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH3)) = N3.frac (19131419235674981391127819880910472255395509315837594976900242983489743637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131419235674981391127819880910472255395509315837594976900242983489743637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131419235674981391127819880910472255395509315837594976900242983489743637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH3)) = q11EdgeS005G023082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 2 3 q11EdgeS005G023082P00AtanH3 q11EdgeS005G023082P00AtanH2 q11EdgeS005G023082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4433087aaca834dd : q11EdgeS005G023082P00AtanH1 = N3.frac (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanH1_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 1 5 = q11EdgeS005G023082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH1 = N3.frac (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4433087aaca834dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH2 = N3.frac (19131419235674981391127819880910472255395509315837594976900242983489743637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a600d906ccb2d1e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4901900036412015025 : Int) * (19131419235674981391127819880910472255395509315837594976900242983489743637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-18756060929593743188028179740915324629585814711722245868614655967904909955037934448768429185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH2) = N3.frac (-18756060929593743188028179740915324629585814711722245868614655967904909955037934448768429185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-18756060929593743188028179740915324629585814711722245868614655967904909955037934448768429185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH2)) = N3.frac (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH2)) = q11EdgeS005G023082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 1 4 q11EdgeS005G023082P00AtanH2 q11EdgeS005G023082P00AtanH1 q11EdgeS005G023082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c0a8b582e5def993 : q11EdgeS005G023082P00AtanH0 = N3.frac (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanH0_exact : hsum (-q11EdgeS005G023082P00AtanDown ^ 2) 0 6 = q11EdgeS005G023082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge8 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (-4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082P00AtanH0 = N3.frac (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0a8b582e5def993
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082P00AtanH1 = N3.frac (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4433087aaca834dd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4901900036412015025 : Int) * (1927375795883329113417944839496690875586404573030549175636032211152363175774919833375333427204991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-9447803484020127419588536633522965603411718176171018002967332663108337855194900051795643917849282598672876046989775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH1) = N3.frac (-9447803484020127419588536633522965603411718176171018002967332663108337855194900051795643917849282598672876046989775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-9447803484020127419588536633522965603411718176171018002967332663108337855194900051795643917849282598672876046989775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH1)) = N3.frac (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082P00AtanDown ^ 2)) * q11EdgeS005G023082P00AtanH1)) = q11EdgeS005G023082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082P00AtanDown ^ 2) 0 5 q11EdgeS005G023082P00AtanH1 q11EdgeS005G023082P00AtanH0 q11EdgeS005G023082P00AtanH1_exact hBridge33
theorem q11EdgeS005G023082P00AtanP0_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6103568cfcefbc96 : q11EdgeS005G023082P00AtanP1 = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP1_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP1 = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6103568cfcefbc96
  have hBridge2 : q11EdgeS005G023082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP0 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4901900036412015025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4901900036412015025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP0 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 0 q11EdgeS005G023082P00AtanP0 q11EdgeS005G023082P00AtanP1 q11EdgeS005G023082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49bc0bbb61a6a251 : q11EdgeS005G023082P00AtanP2 = N3.frac (24028623966976114227929838180825750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP2_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP2 = N3.frac (24028623966976114227929838180825750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49bc0bbb61a6a251
  have hBridge2 : q11EdgeS005G023082P00AtanP1 = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6103568cfcefbc96
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4901900036412015025 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (24028623966976114227929838180825750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP1 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (24028623966976114227929838180825750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24028623966976114227929838180825750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (24028623966976114227929838180825750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP1 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 1 q11EdgeS005G023082P00AtanP1 q11EdgeS005G023082P00AtanP2 q11EdgeS005G023082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c87460c5b7dce7c : q11EdgeS005G023082P00AtanP3 = N3.frac (117785912698650831249498648862087289474733398664403140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP3_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP3 = N3.frac (117785912698650831249498648862087289474733398664403140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c87460c5b7dce7c
  have hBridge2 : q11EdgeS005G023082P00AtanP2 = N3.frac (24028623966976114227929838180825750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49bc0bbb61a6a251
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24028623966976114227929838180825750625 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (117785912698650831249498648862087289474733398664403140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP2 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (117785912698650831249498648862087289474733398664403140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117785912698650831249498648862087289474733398664403140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (117785912698650831249498648862087289474733398664403140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP2 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 2 q11EdgeS005G023082P00AtanP2 q11EdgeS005G023082P00AtanP3 q11EdgeS005G023082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_640418c74e118731 : q11EdgeS005G023082P00AtanP4 = N3.frac (577374769746338932618529791542550010359717184128554625067249589094687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP4_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP4 = N3.frac (577374769746338932618529791542550010359717184128554625067249589094687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_640418c74e118731
  have hBridge2 : q11EdgeS005G023082P00AtanP3 = N3.frac (117785912698650831249498648862087289474733398664403140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c87460c5b7dce7c
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117785912698650831249498648862087289474733398664403140625 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (577374769746338932618529791542550010359717184128554625067249589094687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP3 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (577374769746338932618529791542550010359717184128554625067249589094687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577374769746338932618529791542550010359717184128554625067249589094687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (577374769746338932618529791542550010359717184128554625067249589094687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP3 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 3 q11EdgeS005G023082P00AtanP3 q11EdgeS005G023082P00AtanP4 q11EdgeS005G023082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_34c9bbbd8d44b07a : q11EdgeS005G023082P00AtanP5 = N3.frac (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP5_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP5 = N3.frac (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34c9bbbd8d44b07a
  have hBridge2 : q11EdgeS005G023082P00AtanP4 = N3.frac (577374769746338932618529791542550010359717184128554625067249589094687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_640418c74e118731
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577374769746338932618529791542550010359717184128554625067249589094687890625 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP4 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP4 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 4 q11EdgeS005G023082P00AtanP4 q11EdgeS005G023082P00AtanP5 q11EdgeS005G023082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_caf0ac7d89e8a80b : q11EdgeS005G023082P00AtanP6 = N3.frac (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanP6_exact : (q11EdgeS005G023082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G023082P00AtanP6 = N3.frac (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_caf0ac7d89e8a80b
  have hBridge2 : q11EdgeS005G023082P00AtanP5 = N3.frac (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34c9bbbd8d44b07a
  have hBridge3 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2214023495 : Int) * (2214023495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4901900036412015025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082P00AtanDown ^ 2) = (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanDown) := pow_two q11EdgeS005G023082P00AtanDown
  have hBridge10 : (q11EdgeS005G023082P00AtanDown ^ 2) = N3.frac (4901900036412015025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2830233404842957604862379838410795258839746568911689679856773300265184244595539121123056640625 : Int) * (4901900036412015025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082P00AtanP5 * (q11EdgeS005G023082P00AtanDown ^ 2)) = N3.frac (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082P00AtanP5 * (q11EdgeS005G023082P00AtanDown ^ 2)) = q11EdgeS005G023082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082P00AtanDown ^ 2) 5 q11EdgeS005G023082P00AtanP5 q11EdgeS005G023082P00AtanP6 q11EdgeS005G023082P00AtanP5_exact hBridge19
def q11EdgeS005G023082P00AtanSeries : QI := ⟨((15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Rat) / (9009 * 2 ^ 507)), ((15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G023082P00AtanShifted : QI := ⟨((15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Rat) / (9009 * 2 ^ 507)), ((15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G023082P00AtanPositive : QI := ⟨((15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Rat) / (9009 * 2 ^ 507)), ((15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G023082P00AtanValue : QI := ⟨((-1107005763 : Rat) / 274877906944), ((-2214011525 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3d5308cb2e19a783 : q11EdgeS005G023082P00AtanSeries.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff9965a6c516d59d : q11EdgeS005G023082P00AtanSeries.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanSeries_exact : atser q11EdgeS005G023082P00AtanRatio = q11EdgeS005G023082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082P00AtanRatio q11EdgeS005G023082P00AtanDown q11EdgeS005G023082P00AtanUp q11EdgeS005G023082P00AtanH0 q11EdgeS005G023082P00AtanP6 q11EdgeS005G023082P00AtanSeries
    q11EdgeS005G023082P00AtanDown_exact q11EdgeS005G023082P00AtanUp_exact q11EdgeS005G023082P00AtanH0_exact q11EdgeS005G023082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00AtanDown = N3.frac (2214023495) (549755813888) := by simp only [q11EdgeS005G023082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082P00AtanUp = N3.frac (4428046991) (1099511627776) := by simp only [q11EdgeS005G023082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082P00AtanH0 = N3.frac (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c0a8b582e5def993
  have hBridge7 : q11EdgeS005G023082P00AtanP6 = N3.frac (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_caf0ac7d89e8a80b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (2214023495 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G023082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (2214023495 : Int) * (1747548331019003921895580397984936036517293184405507319598839741732443143671589090137393741292737929218456891750040913457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (3869113063524111974573959937800099040921465084077160812986305162935361123840558809549862521288073448167310545979262249605059672215 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) = N3.frac (3869113063524111974573959937800099040921465084077160812986305162935361123840558809549862521288073448167310545979262249605059672215) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2214023495 : Int) * (13873521230254195144673579803592865012777502793219827776094559561652175905857598416439156872987720772363525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) = N3.frac (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat)) = N3.frac (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((3869113063524111974573959937800099040921465084077160812986305162935361123840558809549862521288073448167310545979262249605059672215 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) - ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat))) = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((3869113063524111974573959937800099040921465084077160812986305162935361123840558809549862521288073448167310545979262249605059672215 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30716301962164092872622229790912088552652866391616825396126954211174818473441631018271087554785544636512391895872802734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (15201779714883306558611783096105443431839541660512298891514483090628754653287960146277243655250687572327981465305421835595694179051543190136876015657246355 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) + ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat))) = N3.frac (15201779714883306558611783096105443431839541660512298891514483090628754653287960146277243655250687572327981465305421835595694179051543190136876015657246355) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((4428046991 : Int) * 549755813888 - (2214023495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082P00AtanUp - q11EdgeS005G023082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((15201779714883306558611783096105443431839541660512298891514483090628754653287960146277243655250687572327981465305421835595694179051543190136876015657246355 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) + ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P00AtanUp - q11EdgeS005G023082P00AtanDown)) = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G023082P00AtanSeries.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d5308cb2e19a783
  have hBridge52 : q11EdgeS005G023082P00AtanSeries.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff9965a6c516d59d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) - ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat))) = q11EdgeS005G023082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanH0) + ((q11EdgeS005G023082P00AtanDown * q11EdgeS005G023082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G023082P00AtanUp - q11EdgeS005G023082P00AtanDown)) = q11EdgeS005G023082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_97000896739add7d : q11EdgeS005G023082P00AtanShifted.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_675e0030acf0c21c : q11EdgeS005G023082P00AtanShifted.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanShifted_exact : atanS q11EdgeS005G023082P00AtanReduced = q11EdgeS005G023082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082P00AtanReduced q11EdgeS005G023082P00AtanRatio q11EdgeS005G023082P00AtanIndex q11EdgeS005G023082P00AtanSeries q11EdgeS005G023082P00AtanShifted
    q11EdgeS005G023082P00AtanIndex_exact q11EdgeS005G023082P00AtanRatio_exact q11EdgeS005G023082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00AtanSeries.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d5308cb2e19a783
  have hBridge5 : q11EdgeS005G023082P00AtanSeries.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff9965a6c516d59d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G023082P00AtanSeries.lo) = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G023082P00AtanSeries.hi) = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G023082P00AtanShifted.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97000896739add7d
  have hBridge17 : q11EdgeS005G023082P00AtanShifted.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_675e0030acf0c21c
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G023082P00AtanSeries.lo) = q11EdgeS005G023082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G023082P00AtanSeries.hi) = q11EdgeS005G023082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G023082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_68abb94cc0c24976 : q11EdgeS005G023082P00AtanPositive.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9335ce979a44ef9 : q11EdgeS005G023082P00AtanPositive.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G023082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082P00AtanPositive_exact : atanP q11EdgeS005G023082P00AtanMagnitude = q11EdgeS005G023082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082P00AtanMagnitude q11EdgeS005G023082P00AtanReduced q11EdgeS005G023082P00AtanShifted q11EdgeS005G023082P00AtanPositive
    q11EdgeS005G023082P00AtanReduced_exact q11EdgeS005G023082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00AtanMagnitude = N3.frac (35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (35857374732861772803 : Int) * 1 ≤ (1 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P00AtanShifted.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97000896739add7d
  have hBridge10 : q11EdgeS005G023082P00AtanShifted.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_675e0030acf0c21c
  have hBridge11 : q11EdgeS005G023082P00AtanPositive.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68abb94cc0c24976
  have hBridge12 : q11EdgeS005G023082P00AtanPositive.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9335ce979a44ef9
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt15 : (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G023082P00AtanShifted.lo = q11EdgeS005G023082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G023082P00AtanShifted.hi = q11EdgeS005G023082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G023082P00AtanValue_exact : atanI q11EdgeS005G023082P00AtanArgument = q11EdgeS005G023082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082P00AtanArgument q11EdgeS005G023082P00AtanMagnitude q11EdgeS005G023082P00AtanPositive q11EdgeS005G023082P00AtanValue
    q11EdgeS005G023082P00AtanMagnitude_exact q11EdgeS005G023082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00AtanArgument = N3.frac (-35857374732861772803) (8903609321450000000000) := by simp only [q11EdgeS005G023082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-35857374732861772803 : Int) * 1 < (0 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G023082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082P00AtanPositive.lo = N3.frac (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_68abb94cc0c24976
  have hBridge10 : q11EdgeS005G023082P00AtanPositive.hi = N3.frac (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a9335ce979a44ef9
  have hBridge11 : (-q11EdgeS005G023082P00AtanPositive.hi) = N3.frac (-15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707) (((9009 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((9009 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (-4428023052 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) ≤ (-15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1149360159696829132175626413048767432540413670021304542122951467762084305874031681574312283841737243877361615997164973029200292774018615833277216459715510272 rfl
  have hInt14 : (-15201779718316391603752990861305249272074726627368881004218184884829211812622063417154595763608089633179910074702257873495200070856363846007812070628482707 : Int) * 1099511627776 < ((-4428023052 : Int)+1) * ((9009 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2625356766579822657513823312227372185036511538657347705999284939940708573717611590738440389664063786749497665577899177975220605046382216936954681787028602879 rfl
  have hBridge15 : (rdn (-q11EdgeS005G023082P00AtanPositive.hi)) = N3.frac (-4428023052) 1099511627776 := root129_rdn_cert (-4428023052 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G023082P00AtanPositive.lo) = N3.frac (-15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605) (((9009 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((9009 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt18 : ((-4428023050 : Int)-1) * ((9009 * 2 ^ 507 : Nat) : Int) < (-15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1149360159696829132222435695649941396282355166497563402397064555449000244686098142649231773836459924557473147599360669719174907286257117571855136459715510271 rfl
  have hInt19 : (-15201779714883306558611783096062870637319982227790844481024278935894777780469179226278211696713999273923791364714098108244761414185337014969196311067402605 : Int) * 1099511627776 ≤ (-4428023050 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2625356766579822657467014029626198221294570042181088845725171852253792634905545129663520899669341106069386133975703481285245990534143715198376761787028602880 rfl
  have hBridge20 : (rup (-q11EdgeS005G023082P00AtanPositive.lo)) = N3.frac (-4428023050) 1099511627776 := root129_rup_cert (-4428023050 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G023082P00AtanValue.lo = N3.frac (-1107005763) (274877906944) := by simp only [q11EdgeS005G023082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G023082P00AtanValue.hi = N3.frac (-2214011525) (549755813888) := by simp only [q11EdgeS005G023082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-4428023052 : Int) * 274877906944 = (-1107005763 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G023082P00AtanPositive.hi)) = q11EdgeS005G023082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-4428023050 : Int) * 549755813888 = (-2214011525 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G023082P00AtanPositive.lo)) = q11EdgeS005G023082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G023082P00 : EV := ⟨⟨((343728761 : Rat) / 549755813888), ((687457527 : Rat) / 1099511627776)⟩, ⟨((-411678976161 : Rat) / 2199023255552), ((-25729935925 : Rat) / 137438953472)⟩, ⟨((-1107005763 : Rat) / 274877906944), ((-2214011525 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G023082P00AtU_exact : edge q11EdgeS005G023082P00U q11EdgeS005G023082Y = q11EdgeS005G023082P00 := by
  refine q11Edge082_exact q11EdgeS005G023082P00U q11EdgeS005G023082Y q11EdgeS005G023082P00LogArgument q11EdgeS005G023082P00AtanArgument q11EdgeS005G023082P00LogValue q11EdgeS005G023082P00AtanValue q11EdgeS005G023082P00
    q11EdgeS005G023082P00LogArgument_exact q11EdgeS005G023082P00AtanArgument_exact q11EdgeS005G023082P00LogValue_exact q11EdgeS005G023082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082P00U = N3.frac (-107572124198585318409) (32210325147922502045000) := by simp only [q11EdgeS005G023082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-107572124198585318409 : Int) * 1 < (0 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge19 : q11EdgeS005G023082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082P00LogValue.lo = N3.frac (-411678976161) (1099511627776) := by simp only [q11EdgeS005G023082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082P00LogValue.hi = N3.frac (-25729935925) (68719476736) := by simp only [q11EdgeS005G023082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-411678976161 : Int) * (2199023255552 : Int) = (-411678976161 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) = N3.frac (-411678976161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-25729935925 : Int) * (137438953472 : Int) = (-25729935925 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) = N3.frac (-25729935925) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082P00AtanValue.lo = N3.frac (-1107005763) (274877906944) := by simp only [q11EdgeS005G023082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082P00AtanValue.hi = N3.frac (-2214011525) (549755813888) := by simp only [q11EdgeS005G023082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-25729935925 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-163168889397 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) - (1 : Rat)) = N3.frac (-163168889397) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-107572124198585318409 : Int) * (-163168889397 : Int) * (4426953379323312276024579850240000 : Int) = (17552424035559315083346149009373 : Int) * 32210325147922502045000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) - (1 : Rat))) = N3.frac (17552424035559315083346149009373) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (155440778768374728792997888 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (-1107005763 : Int) * (155440778768374728792997888 : Int) = (-519119390643205908515625 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.lo) = N3.frac (-519119390643205908515625) (155440778768374728792997888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (155440778768374728792997888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4426953379323312276024579850240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((17552424035559315083346149009373 : Int) * 155440778768374728792997888 + (-519119390643205908515625 : Int) * 4426953379323312276024579850240000) * (4426953379323312276024579850240000 : Int) = (2767903790040810808821149009373 : Int) * 4426953379323312276024579850240000 * 155440778768374728792997888 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.lo)) = N3.frac (2767903790040810808821149009373) (4426953379323312276024579850240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-411678976161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2610702231713 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) - (1 : Rat)) = N3.frac (-2610702231713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (252068519819120983688232304640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-107572124198585318409 : Int) * (-2610702231713 : Int) * (252068519819120983688232304640000 : Int) = (999426280125817446148800720657 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) - (1 : Rat))) = N3.frac (999426280125817446148800720657) (252068519819120983688232304640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (-2214011525 : Int) * (27668458620770701725153624064 : Int) = (-92403251492754983021484375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.hi) = N3.frac (-92403251492754983021484375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (252068519819120983688232304640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((999426280125817446148800720657 : Int) * 27668458620770701725153624064 + (-92403251492754983021484375 : Int) * 252068519819120983688232304640000) * (70831254069172996416393277603840000 : Int) = (44286460893901945832813002504617 : Int) * 252068519819120983688232304640000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.hi)) = N3.frac (44286460893901945832813002504617) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4426953379323312276024579850240000 : Nat) := by decide +kernel
  have hInt79 : (687457522 : Int) * 4426953379323312276024579850240000 ≤ (2767903790040810808821149009373 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2767903790040810808821149009373 : Int) * 1099511627776 < ((687457522 : Int)+1) * 4426953379323312276024579850240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.lo))) = N3.frac (687457522) 1099511627776 := root129_rdn_cert (687457522 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((687457527 : Int)-1) * 70831254069172996416393277603840000 < (44286460893901945832813002504617 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (44286460893901945832813002504617 : Int) * 1099511627776 ≤ (687457527 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.hi))) = N3.frac (687457527) 1099511627776 := root129_rup_cert (687457527 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082P00.g.lo = N3.frac (343728761) (549755813888) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (687457522 : Int) * 549755813888 = (343728761 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.lo))) = q11EdgeS005G023082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082P00.g.hi = N3.frac (687457527) (1099511627776) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (687457527 : Int) * 1099511627776 = (687457527 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082P00AtanValue.hi))) = q11EdgeS005G023082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082P00.l.lo = N3.frac (-411678976161) (2199023255552) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-411678976161 : Int) * 2199023255552 = (-411678976161 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.lo) = q11EdgeS005G023082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082P00.l.hi = N3.frac (-25729935925) (137438953472) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-25729935925 : Int) * 137438953472 = (-25729935925 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082P00LogValue.hi) = q11EdgeS005G023082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082P00.a.lo = N3.frac (-1107005763) (274877906944) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1107005763 : Int) * 274877906944 = (-1107005763 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082P00AtanValue.lo = q11EdgeS005G023082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082P00.a.hi = N3.frac (-2214011525) (549755813888) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-2214011525 : Int) * 549755813888 = (-2214011525 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082P00AtanValue.hi = q11EdgeS005G023082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082P00_exact : edge (q11EdgeS005G023082X - pinnedEdge 0) q11EdgeS005G023082Y = q11EdgeS005G023082P00 := by
  rw [q11EdgeS005G023082P00U_exact]
  exact q11EdgeS005G023082P00AtU_exact

end Li2Lean.P0.Q11Data
end
